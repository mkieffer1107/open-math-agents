"""Exact trace bounds for a hypothetical 136-vertex 12-regular C4-free graph."""
from fractions import Fraction as F
from math import comb, isqrt

n = 136
degree = 18
coeff = [F(0) for _ in range(degree + 1)]
power = [1]
for j in range(degree + 1):
    c = F(comb(2*j,j), 44**j)
    for i, x in enumerate(power):
        coeff[i] += c*x
    # Coordinates of D^(j+1) in cubic nonbacktracking walk matrices.
    new = [0] * (len(power) + 1)
    for i, x in enumerate(power):
        new[i+1] += x
        if i == 1:
            new[0] += 3*x
        if i >= 2:
            new[i-1] += 2*x
    power = new

tail = n * F(3,11)**(degree+1) / (1-F(3,11))
tail += n * sum(coeff[i] * 3 * 2**(i-1) for i in range(3,degree+1))

def sqrt_interval(num, den):
    scale = 10**12
    low = isqrt(num * scale**2 // den)
    return F(low,scale), F(low+1,scale)

root11 = sqrt_interval(11,1)
root118 = sqrt_interval(11,8)
if __name__ == "__main__":
    # Use the unique even residue with t=1-low modulo 5.
    # Keep the finite loops small by bounding s first.
    feasible = {}
    for s in range(-135,136,2):
        lhs = [s*x+12*y for x in root11 for y in root118]
        if max(lhs)<0 or min(lhs)>2*n*coeff[1]+6*n*coeff[2]+tail:
            continue
        for low in range(0,n+1,3):
            t0=next(t for t in range(0,10,2) if (t+low-1)%5==0)
            for t in range(t0,6*(n-low)+1,10):
                lower=2*low*coeff[1]+t*coeff[2]
                if lower<=max(lhs) and lower+tail>=min(lhs):
                    feasible.setdefault(s,[]).append(low)
                    break
    assert feasible == {-3:list(range(15,43,3)), -1:list(range(105,115,3))}
    # No high vertex can meet two low vertices in the same triangle.
    final={s:[x for x in vals if 10*x<=6*(136-x)] for s,vals in feasible.items()}
    final={s:v for s,v in final.items() if v}
    assert final=={-3:list(range(15,43,3))}
    print(final)
