#ifndef RAMSEY_SEARCH_SUPPORT_HPP
#define RAMSEY_SEARCH_SUPPORT_HPP

#include "ramsey_search.h"
#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cuda_runtime.h>
#include <fstream>
#include <stdexcept>
#include <string>
#include <unistd.h>
#include <vector>

namespace ramsey_detail {

inline void cuda_check(cudaError_t code) {
    if (code != cudaSuccess)
        throw std::runtime_error(cudaGetErrorString(code));
}

template <class T> class DeviceArray {
  public:
    explicit DeviceArray(size_t count = 1) { cuda_check(cudaMalloc(&data_, count * sizeof(T))); }
    DeviceArray(const DeviceArray &) = delete;
    DeviceArray &operator=(const DeviceArray &) = delete;
    ~DeviceArray() {
        if (data_)
            cudaFree(data_);
    }
    T *get() const { return data_; }
    void release() {
        T *data = data_;
        data_ = nullptr;
        cuda_check(cudaFree(data));
    }

  private:
    T *data_ = nullptr;
};

// Publish a completed file atomically. A later failure cannot overwrite
// a caller's existing successful scan or leave a partial scan at its path.
class OutputFile {
  public:
    explicit OutputFile(const char *target) : target_(target) {
        std::string pattern = target_ + ".tmp-XXXXXX";
        std::vector<char> name(pattern.begin(), pattern.end());
        name.push_back('\0');
        int fd = mkstemp(name.data());
        if (fd < 0)
            throw std::runtime_error(std::string("opening output: ") + std::strerror(errno));
        try {
            temporary_ = name.data();
            if (close(fd) != 0)
                throw std::runtime_error("closing temporary output descriptor");
            stream.exceptions(std::ios::badbit | std::ios::failbit);
            stream.open(temporary_);
        } catch (...) {
            if (temporary_.empty())
                close(fd);
            std::remove(name.data());
            throw;
        }
    }
    OutputFile(const OutputFile &) = delete;
    OutputFile &operator=(const OutputFile &) = delete;
    ~OutputFile() {
        if (!temporary_.empty())
            std::remove(temporary_.c_str());
    }
    void publish() {
        stream.close();
        if (std::rename(temporary_.c_str(), target_.c_str()) != 0)
            throw std::runtime_error(std::string("publishing output: ") + std::strerror(errno));
        temporary_.clear();
    }
    std::ofstream stream;

  private:
    std::string target_, temporary_;
};

template <class Callback>
int call(const char *path, RamseyReport *report, char *error, size_t error_size,
         Callback callback) noexcept {
    if (error && error_size)
        error[0] = '\0';
    if (report)
        *report = {};
    auto fail = [&](const char *message) noexcept {
        if (error && error_size)
            std::snprintf(error, error_size, "%s", message);
        return 1;
    };
    if (!path || !*path || !report || (!error && error_size))
        return fail("a path, report, and valid diagnostic buffer are required");
    try {
        RamseyReport completed{};
        callback(completed);
        *report = completed;
        return 0;
    } catch (const std::exception &e) {
        return fail(e.what());
    } catch (...) {
        return fail("unknown native search exception");
    }
}

} // namespace ramsey_detail
#endif
