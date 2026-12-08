"""Exact rational certificate for the alternate sufficient variance gate.
This checks arithmetic only, not the analytic variance hypothesis or GRH.
Source: manuscript v0.17, Cor. 8.2 and Thm. 10.1.
"""
from fractions import Fraction as Q
c = Q(7,6)
J = Q(79407967,63840000)
C = Q(6694846947,729797600000)
projection_fraction = Q(313799669,743871883)
# Alternating sine series gives sin(c) >= sine_lower > 0;
# classical pi < 355/113 gives F_c <= F_upper.
sine_lower = c-c**3/6+c**5/120-c**7/5040
assert sine_lower > 0
F_upper = Q(355,113)*c/sine_lower**2
B = Q(33,25)
residual = B-projection_fraction
assert residual == Q(16702780414,18596797075)
simple_lower = 2-J-(B*F_upper-1)*C
assert simple_lower > Q(7128,10000)
assert Q(5,4)-projection_fraction == Q(2464160739,2975487532)
print("Conditional lower proportion:", float(simple_lower))
print("Alternate residual threshold:", residual, float(residual))
# The original stronger target 5/4 remains unchanged.
# No bound on actual prime residual energy is established here.
