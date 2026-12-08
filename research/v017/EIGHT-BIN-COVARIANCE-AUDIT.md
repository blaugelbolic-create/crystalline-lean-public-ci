# Eight-bin real covariance gate: exact multiplier and new arithmetic interface

This extends the interval variance criterion of v0.17, Sections 8.1--8.3,
and the exact positive quartic witness. No manuscript result is removed.
It is an ordinary proof with a rational certificate, not a proof of
the remaining asymptotic arithmetic upper bound.

Let h=163/100, a=(1,1.15,1.43,-6.37,6.37,-1.43,-1.15,-1).
Set k_T(x)=a_j on [jh/T,(j+1)h/T), j=0,...,7, zero elsewhere.
Its integral is zero. Define
  W_t = integral |sum_j a_j nu_t([y+jh/T,y+(j+1)h/T])|^2 dy.
Use the same long-window weighting 2 kappa(v) as in section 8.1,
writing W_T for its integral. For clarity all variance integrals
use half-open intervals; endpoints have measure zero in y.

## Exact covariance identity

Write d=(-a_0,a_0-a_1,...,a_6-a_7,a_7), so sum d=0. For any primitive
F of the signed measure, sum d_j F(y+jh/T) equals the filtered signal.
For real numbers x_j and sum d=0:
  (sum d_j x_j)^2 = -sum_{i<j} d_i d_j (x_i-x_j)^2.
This holds pointwise even if the primitive itself is not in L2.
Integrate in y, and then v, to obtain
  W_T = sum_{k=1}^8 c_k V_T(k h/T),
  c_k=-sum_i d_i d_{i+k}.
The exact c_k are in check_eight_bin_gate.py.
Their weighted sum sum k c_k = E = sum a_j^2 =449443/5000.

## Exact frequency transfer

Use Fourier transform exp(-i tau u), with real filters and measures.
After centering, the multiplier at tau=zT has absolute value
  T^-1 |4 sin(zh/2)/z sum_{j=0}^3 a_j sin((7-2j)zh/2)|.
The rational script certifies min over 1<=z<=2 is >=15.06
in the dimensionless multiplier: 1001 Taylor interval bounds,
then the global derivative bound integral |u k_1(u)| du =62.198029.
Plancherel, with both positive and negative bands, yields
  I_T <= pi T^2 W_T/(15.06)^2 + o(T log T)
for the original prime polynomial. The removed smooth term is
negligible in that height band by the original integration-by-parts
estimate. If
  W_T <= (B+o(1)) (h/T) E c_f log(T) C,
then K <= (5201403839/2562880680) B < 2.03 B.
For comparison the previous adjacent-interval factor pi^2/4 is
about 2.4674, and the original single interval at c=7/6 gives
pi*c/sin(c)^2 about 4.3356. These compare multiplier factors, NOT
the truth or difficulty of the different arithmetic hypotheses.

For the positive quartic witness A=61/50,b=679/1000,d=299/1000,
the verified exact J,C imply:
  B <= 3  =>  liminf N_s(T)/N(T) > 0.7158748 under RH.
This exceeds the old v0.17 conditional bound 0.7155987519, but is
conditional on the new signed covariance bound. No numerical record
for actual zeros is asserted.

## Removal of the smooth main term

For q_t(u)=exp(u/2) f(u-t), a fixed smooth translated compact filter,
sum a_j integrals of q_t over the bins is k_T*q_t up to reflection.
Since integral k_T=0, subtract q_t(y) inside the convolution.
Its pointwise size is O_f(exp(t/2)/T^2) on a bounded log window.
Consequently the weighted squared norm of the continuous signal is
O_f(T^{A-4}), o(T^-1 log T). Under RH the known Selberg order for
each fixed k h/T gives W_T=O(log T/T), by Cauchy--Schwarz.
Thus removing the continuous term changes the weighted squared
norm by o(log T/T). Unlike the original nonnegative overlap kernel,
the new signed autocorrelation has integral zero. The arithmetic
pair expansion no longer contains a separate large continuous main
term. It still contains signed prime-pair sums; dropping negative
terms or assuming cancellation is NOT justified.

## Adversarial limitations

The positive and negative coefficients in the exact identity make
substituting individual upper bounds invalid. If each V_T(k h/T)
has a normalized error bounded by epsilon relative to its diagonal,
the worst-case amplification in the signed sum relative to its
diagonal is sum k |c_k|/E =2838017/449443, about 6.3145.
The new gate cannot be derived from an upper bound on one V_T(s).
The known 1.4283 constant in Carneiro--Chandee--Chirre--Milinovich,
arXiv:2108.09258, Corollary 4, concerns a cumulative large-beta
Selberg integral; it does not supply these narrow weighted
covariances. The old order-preserving countermodel still prevents
claiming a numerical bound from mere Selberg order and scalar ramps.
What remains is actual signed prime-pair control, or another
source of equivalent information. This note does not close it.
