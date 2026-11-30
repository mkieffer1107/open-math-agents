"""Exact enclosures for the finite parameters in CubicLeaveFamily."""
from fractions import Fraction as F
from math import isqrt

def bounds(x):
    scale=10**12
    v=isqrt(x*scale*scale)
    return F(v,scale), F(v+1,scale)

for t in range(3,7):
    k=4*t*t+2*t
    n=k*k-k+4
    q=k-1
    low,high=bounds(k-4)
    lo=-k/low
    hi=-k/high+(k*bounds(k)[1]+k+4)/(q*bounds(q)[0])
    hi+=27*n/(8*q*bounds(q)[0]*(q-3))
    assert -2*t-1<lo<=hi<-2*t+1
    print(t,k,lo*1000//1,-((-hi*1000)//1))


def odd_degree_bounds(k):
    n = k*k-k+4
    q = k-1
    root_q_low, root_q_high = bounds(q)
    root_principal_low, root_principal_high = bounds(q-3)
    lower = -k/root_principal_low + n/(2*q*root_q_high)
    upper = -k/root_principal_high + n/(2*q*root_q_low)
    upper += 3*n/(4*q*q*root_q_low)
    upper += 135*n/(16*q*q*root_q_low*(q-3))
    return lower, upper


for degree in (11, 13):
    lower, upper = odd_degree_bounds(degree)
    assert -3 < lower <= upper < -1
    print("odd", degree, lower*1000//1, -((-upper*1000)//1))
