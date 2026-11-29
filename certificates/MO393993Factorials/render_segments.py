"""Write Lean certificates covering all 1,999 factorial-recurrence blocks."""

from pathlib import Path


def compose(ranges):
    if len(ranges) == 1:
        return ranges[0]
    mid = len(ranges) // 2
    return f"(join_intervals {compose(ranges[:mid])} {compose(ranges[mid:])})"


def render(directory):
    names = []
    namespace = "namespace OMA.Factorial393\n"
    for low in range(0, 1999, 4):
        high = min(1999, low + 4)
        group = len(names)
        name = f"Segment{group:03}"
        names.append(name)
        body = ["import Factorial393.Code\n\n", namespace,
                "set_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n"]
        for i in range(low, high):
            body.append(f"private theorem v{i} : Valid {i} := by unfold Valid; decide +kernel\n")
        body.extend([f"theorem range{group} : ∀ i, {low} ≤ i → i < {high} → Valid i := by\n",
                     "  intro i hlo hhi\n  interval_cases i\n"])
        body.extend(f"  · exact v{i}\n" for i in range(low, high))
        body.append("\nend OMA.Factorial393\n")
        (directory / f"{name}.lean").write_text("".join(body))
    tree = compose([f"range{i}" for i in range(len(names))])
    body = [f"import Factorial393.{name}\n" for name in names]
    body.extend(["\n", namespace, "theorem all_blocks : ∀ i, 0 ≤ i → i < 1999 → Valid i :=\n",
                 f"  {tree}\n", "\nend OMA.Factorial393\n#print axioms OMA.Factorial393.all_blocks\n"])
    (directory / "Checked.lean").write_text("".join(body))
    return names


if __name__ == "__main__":
    render(Path(__file__).resolve().parent / "Factorial393")
