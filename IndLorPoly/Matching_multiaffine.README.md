# Why the multi-affine coefficients count sets

Fix an output set $T$ of size $r$. Expand the elementary symmetric polynomial
as a sum of square-free input monomials $x^B$ with $|B|=r$.

1. [`smatching_ind_iff`](Matching_verified.lean) identifies a supported matrix
   with row and column sums $1_B$ and $1_T$ with the existence of a matching
   bijection between the two sets.
2. [`coeff_IS_monomial_ind`](Multiaffine_verified.lean) gives coefficient one
   for $y^T$ when such a matching exists, and zero otherwise. Multiple
   bijections between the same sets contribute just once.
3. [`coeff_IS_elementary`](OperatorCompatibility.lean) sums these indicators
   over $B$, giving $C_T(S)$.
4. [`maf_IS_elementary`](MainTheorem_verified.lean) removes the terms with
   repeated variables. The resulting polynomial is $f_{S,r}$.

For example, if $S_1=S_2=\{1,2\}$, there are two matching bijections for
$T=\{1,2\}$ but only one possible image set. Thus $C_T(S)=1$.
