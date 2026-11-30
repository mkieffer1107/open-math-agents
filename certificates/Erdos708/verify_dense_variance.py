"""Check the rational scalar margins in the dense variance interval bound."""
from fractions import Fraction as F


def phi(s):
    return s*s/2-s**3/6


def phi_prime(s):
    return s-s*s/2


def psi(s):
    return s-s*s/2


def log_bounds(x, terms=6):
    # log((1+x)/(1-x)) = 2 sum x^(2j+1)/(2j+1).
    low = 2*sum(x**(2*j+1)/(2*j+1) for j in range(terms))
    return low, low+2*x**(2*terms+1)/((2*terms+1)*(1-x*x))


def main():
    lo,hi = log_bounds(F(1,5))
    slo,shi = log_bounds(F(1,7))
    assert F(".405")<lo<hi<F(".4055")
    assert F(".2876")<slo<shi<F(".288") and slo/hi>F(".709")
    assert F(36,25)-(F(36,25)+F(36,25)**2)/8>1
    c,r,k,m = map(F,(".5945",".3065",".709",".405"))
    bound = F(3,13)
    z = r+k*m
    integral = m*psi(r)+k*m*m*(1-r)/2-k*k*m**3/6
    quad = F(".20275")
    tangent = F(".42")
    aa = phi(tangent)+phi_prime(tangent)*(c-tangent)+quad*(c-tangent)**2+integral
    bb = phi_prime(tangent)+2*quad*(c-tangent)+m*(1-r)-k*m*m/2
    cc = 2-m/2+quad
    assert z==F(".593645") and psi(z)<F(".418") and 3-z>F("2.406")
    assert aa>F(".27979") and bb<F(".62529") and cc==F("2.00025")
    assert aa-bb*bb/(4*cc)>F(".2309")>bound
    a = F(".27979")-F(".418")**2/4
    b = -F(".62529")+F(".418")*F("2.406")/2
    q = cc-F("2.406")**2/4
    assert a>=F(".236109") and b>=-F(".122436") and q>=F(".553041")
    a,b,q = F(".236109"),-F(".122436"),F(".553041")
    assert a-b*b/(4*q)>F(".22932")
    end = F(".05")
    assert b+2*q*end<0 and a+b*end+q*end**2>F(".23136")
    loss = F(".44")*(z-F(".56"))**2/(2*k)
    gain = F(".44")*F(3,8)*m**3/6
    assert loss<F(".00036") and gain>F(".00182")
    assert z-end+F(3,8)*m*m/4<F(".56")
    assert F(".23136")-F(".00036")>bound and F(".22932")+F(".00182")>bound
    assert phi(F(".8"))>bound and phi_prime(c)>psi(F(".56"))
    assert phi(c)+integral-F(".00036")-psi(F(".56"))**2/4>F(".239")>bound
    assert F(".405")**2-F(".32")*F(".405")-F(".16")**2+phi(F(".4"))+F(".32")*F(".6")>F(".270")
    print("All rational margins exceed the required bounds.")


if __name__=="__main__":
    main()
