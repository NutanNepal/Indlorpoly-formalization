# Matrix substitution and support

[Sec3_functorial.lean](Sec3_functorial.lean) works over the rationals.
`Tmat M` replaces each input variable by the linear form given by its row
of $M$. The composition law `Tmat_mul` reads

$$
T_{M_1 M_2}=T_{M_2}\circ T_{M_1}.
$$

For the incidence matrix of $S$, the coefficient of $y^\beta$ in the image
of $\prod_{i\in A}x_i$ is nonzero exactly when each $i\in A$ can choose
a neighbor so that output $j$ is chosen $\beta_j$ times.
`AS_support_eq_smatching` proves this by expanding the product of linear
forms and translating choices into a supported weight matrix.

The theorem concerns square-free inputs. Proposition 3.2 and Examples 3.4
and 3.6 remain open.
