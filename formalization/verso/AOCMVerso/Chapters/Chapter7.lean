import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#doc (Manual) "7. Newtonian Particle Systems" =>
%%%
tag := "chapter-7"
file := "chapter-7"
htmlSplit := .never
number := false
%%%

# Particle models and interactions
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "7.1" "Newtonian particle model" "paper-7-1"
Let $`N,d` be positive integers, $`Q=(\mathbb R^d)^N`, and $`D\subseteq\mathbb R\times TQ`
be a nonempty open set. Use the flat connection $`\nabla^0` and Cartesian
representatives $`q=(q_i)_{i=1}^N`, $`v_q\leftrightarrow(v_i)_{i=1}^N`,
$`w_q\leftrightarrow(w_i)_{i=1}^N`, with $`q_i,v_i,w_i\in\mathbb R^d`.
Given masses $`m=(m_i)_{i=1}^N\in(0,\infty)^N` and resultant
force laws $`f=(f_i)_{i=1}^N\in C^1(D,\mathbb R^d)^N`, the Newtonian model
$`\mathcal M_F=(Q,D,g,\nabla^0,F)` specified by


$$`\begin{aligned}
g_q(v_q,w_q)&:=\sum_{i=1}^N m_i\langle v_i,w_i\rangle,\\
F(z)[w_q]&:=\sum_{i=1}^N\langle f_i(z),w_i\rangle,
\qquad z=(t,(q,v_q))\in D,
\end{aligned}`


is called a _Newtonian particle model_.

:::aocm_links
[Paper, p. 40](/../output/pdf/aocm.pdf#page=40) · {bpref "lean:AOCM.Particles.Model"}[`Particles.Model`] · {bpref "lean:AOCM.Particles.Model.toNewtonianModel"}[`Particles.Model.toNewtonianModel`] · {bpref "lean:AOCM.Particles.Model.toEvolutionModel"}[`Particles.Model.toEvolutionModel`] · {bpref "lean:AOCM.Particles.Model.Motion"}[`Particles.Model.Motion`]
:::
::::

:::aocm_proof
The stated $`Q,D` satisfy the configuration-manifold and evolution-domain
conditions. The constant metric $`g` is smooth and positive definite
because every $`m_i>0`, and $`\nabla^0` is smooth and torsion-free.
The displayed force coefficients are $`C^1`, so
$`F\in\operatorname{Force}^1(D)`. Hence the tuple satisfies
Definition [4.9](/chapter-4/#paper-4-9).
:::

::::aocm_block "Proposition" "7.2" "Newton's second law (constant-mass form)" "paper-7-2"
Let $`\mathcal M_F` be a Newtonian particle model on $`D`,
with masses $`m_i` and resultant force laws $`f_i`, $`1\leq i\leq N`.
For every nonempty open interval $`I\subseteq\mathbb R` and
$`\gamma\in\operatorname{Adm}_D(I)`,
$`\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)` if and only if


$$`m_i\ddot\gamma_i(t)=f_i\bigl((t,(\gamma(t),\dot\gamma(t)))\bigr),
\qquad t\in I,\quad i=1,\ldots,N.`



:::aocm_links
[Paper, p. 40](/../output/pdf/aocm.pdf#page=40) · {bpref "lean:AOCM.Particles.Model.newton_second_law"}[`Particles.Model.newton_second_law`] · {bpref "lean:AOCM.Particles.Model.realizesModel"}[`Particles.Model.realizesModel`]
:::
::::

:::aocm_proof
In Cartesian coordinates, $`\nabla^0_{\dot\gamma}\dot\gamma=\ddot\gamma`.
The Newtonian principle in Definition [4.8](/chapter-4/#paper-4-8),
tested on vectors with only their $`i`-th component nonzero, gives
these equations.
:::

::::aocm_block "Definition" "7.3" "Force decomposition: external and pair contributions" "paper-7-3"
Let $`\mathcal M_F` be a Newtonian particle model with
$`N` particles in $`\mathbb R^d`, domain $`D`, and resultant laws $`f_i`. Let


$$`\begin{aligned}
f_i^{\mathrm{ext}}&\in C^1(D,\mathbb R^d) &&(1\leq i\leq N),\\
f_{ij}&\in C^1(D,\mathbb R^d) &&(1\leq i,j\leq N,\ i\neq j).
\end{aligned}`


These families form an _interaction decomposition_, or
_force decomposition into external and pair contributions_, if and only if


$$`\forall z\in D,\quad\forall i\in\{1,\ldots,N\},\qquad
f_i(z)=f_i^{\mathrm{ext}}(z)+\sum_{j\neq i}f_{ij}(z).`



:::aocm_links
[Paper, p. 40](/../output/pdf/aocm.pdf#page=40) · {bpref "lean:AOCM.Particles.Interaction"}[`Particles.Interaction`]
:::
::::

:::aocm_block "Remark" "" "" ""
The component $`f_{ij}` represents force on particle $`i` due to
particle $`j`. An interaction decomposition specifies which contributions
to the net force are attributed to other particles and which to the
environment. Simon distinguishes these component forces from their
resultant ([Simon 1947](/references/#cite-simon1947), Section V, Definitions 10–11).
The motion equation alone neither selects a decomposition nor imposes
action–reaction on its terms.
:::

::::aocm_block "Definition" "7.4" "Newton's third law (reciprocal form)" "paper-7-4"
Let $`\mathcal M_F` be a Newtonian particle model with $`N`
particles in $`\mathbb R^d`, domain $`D`, and an interaction decomposition


$$`f_i=f_i^{\mathrm{ext}}+\sum_{j\ne i}f_{ij},\qquad 1\le i\le N.`


The decomposition satisfies
_Newton's third law in reciprocal form_,
also called the _action–reaction condition_, if and only if


$$`\begin{gathered}
\forall z\in D,\quad\forall i,j\in\{1,\ldots,N\},\\
 i\neq j\quad\Longrightarrow\quad f_{ij}(z)=-f_{ji}(z).
\end{gathered}`



:::aocm_links
[Paper, p. 41](/../output/pdf/aocm.pdf#page=41) · {bpref "lean:AOCM.Particles.Interaction.Reciprocal"}[`Particles.Interaction.Reciprocal`]
:::
::::

:::aocm_block "Remark" "" "" ""
Reciprocity is an additional restriction on the interaction terms,
distinct from the net-force equation of Newton's second law
([Newton 1846](/references/#cite-newton1846), Laws II–III). Noll and Seguin instead derive reciprocity
from additive interactions and force balance for every part, including
inertial forces ([Noll and Seguin 2010](/references/#cite-nollseguin2010), Sections 2 and 8).
That subsystem-balance framework is not assumed here.
:::

::::aocm_block "Definition" "7.5" "Central pair forces" "paper-7-5"
Let $`\mathcal M_F` be a Newtonian particle model with $`N`
particles in $`\mathbb R^d`, domain $`D`, and an interaction decomposition


$$`f_i=f_i^{\mathrm{ext}}+\sum_{j\ne i}f_{ij},\qquad 1\le i\le N.`


The decomposition consists of
_central pair forces_,
or satisfies the _centrality condition_, if and only if


$$`\begin{gathered}
\forall z=(t,(q,v_q))\in D,\quad
\forall i,j\in\{1,\ldots,N\},\\
 i\neq j\quad\Longrightarrow\quad(q_i-q_j)\wedge f_{ij}(z)=0.
\end{gathered}`



:::aocm_links
[Paper, p. 41](/../output/pdf/aocm.pdf#page=41) · {bpref "lean:AOCM.Particles.Interaction.Central"}[`Particles.Interaction.Central`]
:::
::::

:::aocm_block "Remark" "" "" ""
At distinct particle positions, centrality requires the pair force
to lie along their separation. Equal-and-opposite forces can have a
different direction: they then cancel in the net force but can form
a couple. The separate conditions identify what is used in the
linear- and angular-momentum balances
([Feynman et al. 1963](/references/#cite-feynman1963force), Sections 10–2 and 18–4).
At coincident positions the displayed centrality condition imposes
no direction; singular interactions may exclude those states through $`D`.
:::

# Linear momentum and center of mass
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "7.6" "Total linear momentum" "paper-7-6"
For a Newtonian particle model $`\mathcal M_F` on $`D`,
with masses $`m_1,\ldots,m_N` and positions in $`\mathbb R^d`, the
_total linear momentum_ is


$$`p_{\mathrm{tot}}:D\to\mathbb R^d,\qquad
p_{\mathrm{tot}}\bigl((t,(q,v_q))\bigr):=\sum_{i=1}^N m_i v_i.`



:::aocm_links
[Paper, p. 41](/../output/pdf/aocm.pdf#page=41) · {bpref "lean:AOCM.Particles.Model.linearMomentum"}[`Particles.Model.linearMomentum`]
:::
::::

::::aocm_block "Theorem" "7.7" "Linear-momentum balance" "paper-7-7"
Let $`\mathcal M_F` be a Newtonian particle model with $`N`
particles in $`\mathbb R^d`, domain $`D`, masses $`m=(m_i)_{i=1}^N`,
and a reciprocal interaction decomposition
$`f_i=f_i^{\mathrm{ext}}+\sum_{j\ne i}f_{ij}`. For every
nonempty open interval $`I\subseteq\mathbb R`,
$`\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)`, and $`t\in I`,


$$`\frac{d}{dt}(p_{\mathrm{tot}}\circ\ell_\gamma)(t)
=\sum_{i=1}^N f_i^{\mathrm{ext}}(\ell_\gamma(t)).`



:::aocm_links
[Paper, p. 42](/../output/pdf/aocm.pdf#page=42) · {bpref "lean:AOCM.Particles.Model.linearMomentum_balance"}[`Particles.Model.linearMomentum_balance`]
:::
::::

:::aocm_proof
By Proposition [7.2](/chapter-7/#paper-7-2), at every $`t\in I`,


$$`\begin{aligned}
\frac{d}{dt}\sum_i m_i\dot\gamma_i(t)
 &=\sum_i f_i(\ell_\gamma(t))\\
 &=\sum_i f_i^{\mathrm{ext}}(\ell_\gamma(t))
   +\sum_{i<j}(f_{ij}+f_{ji})(\ell_\gamma(t)).
\end{aligned}`


Every term in the last sum vanishes.
:::

:::aocm_block "Remark" "" "" ""
Constant particle masses and cancellation of internal forces give
this balance; a vanishing external resultant gives conservation.
Action–reaction is a sufficient cancellation hypothesis for this
particle model. In electrodynamics, particles exchange momentum with
the field, so their pair forces need not satisfy it
([Feynman et al. 1964](/references/#cite-feynman1964lectures), §27–6). A balance for matter and fields
requires the field contribution as well.
:::

::::aocm_block "Theorem" "7.8" "Conservation of total linear momentum" "paper-7-8"
Let $`\mathcal M_F` be a Newtonian particle model with $`N`
particles in $`\mathbb R^d`, domain $`D`, masses $`m=(m_i)_{i=1}^N`,
and a reciprocal interaction decomposition
$`f_i=f_i^{\mathrm{ext}}+\sum_{j\ne i}f_{ij}`.
Assume $`\sum_{i=1}^N f_i^{\mathrm{ext}}=0` on $`D`. For every nonempty open
interval $`I\subseteq\mathbb R` and $`\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)`,
the function
$`p_{\mathrm{tot}}\circ\ell_\gamma` is constant on $`I`.

:::aocm_links
[Paper, p. 42](/../output/pdf/aocm.pdf#page=42) · {bpref "lean:AOCM.Particles.Model.linearMomentum_conserved"}[`Particles.Model.linearMomentum_conserved`]
:::
::::

:::aocm_proof
Theorem [7.7](/chapter-7/#paper-7-7) gives zero derivative on the interval
of motion.
:::

::::aocm_block "Definition" "7.9" "Center of mass" "paper-7-9"
For a Newtonian particle model $`\mathcal M_F` with
configuration manifold $`Q=(\mathbb R^d)^N` and masses $`m_1,\ldots,m_N`, the
_center-of-mass map_ is


$$`c:Q\to\mathbb R^d,\qquad
c(q):=\frac{\sum_i m_iq_i}{\sum_i m_i}.`



:::aocm_links
[Paper, p. 42](/../output/pdf/aocm.pdf#page=42) · {bpref "lean:AOCM.Particles.Model.centerOfMass"}[`Particles.Model.centerOfMass`] · {bpref "lean:AOCM.Particles.Model.totalMass_positive"}[`Particles.Model.totalMass_positive`]
:::
::::

::::aocm_block "Theorem" "7.10" "Center-of-mass theorem" "paper-7-10"
Let $`\mathcal M_F` be a Newtonian particle model with $`N`
particles in $`\mathbb R^d`, domain $`D`, masses $`m=(m_i)_{i=1}^N`,
and a reciprocal interaction decomposition
$`f_i=f_i^{\mathrm{ext}}+\sum_{j\ne i}f_{ij}`. For every
nonempty open interval $`I\subseteq\mathbb R`,
$`\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)`, and $`t\in I`,


$$`\left(\sum_i m_i\right)\frac{d^2}{dt^2}(c\circ\gamma)(t)
 =\sum_i f_i^{\mathrm{ext}}(\ell_\gamma(t)).`



:::aocm_links
[Paper, p. 42](/../output/pdf/aocm.pdf#page=42) · {bpref "lean:AOCM.Particles.Model.centerOfMass_balance"}[`Particles.Model.centerOfMass_balance`]
:::
::::

:::aocm_proof
Differentiate
$`\left(\sum_i m_i\right)(c\circ\gamma)'=p_{\mathrm{tot}}\circ\ell_\gamma`
and apply Theorem [7.7](/chapter-7/#paper-7-7).
:::

:::aocm_block "Remark" "" "" ""
Newton's Corollaries III–IV to the laws of motion give the historical
antecedents of conserved total momentum and uniform center-of-mass
motion for an isolated system ([Newton 1846](/references/#cite-newton1846)).
Here the balance retains the external resultant; setting it to zero
recovers uniform center-of-mass motion. The derivation uses constant
masses and cancellation of internal forces, without centrality
([Feynman et al. 1963](/references/#cite-feynman1963force), §18–1).
:::

# Angular momentum about a fixed point
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "7.11" "Total angular momentum" "paper-7-11"
For a Newtonian particle model $`\mathcal M_F` on $`D`,
with masses $`m_1,\ldots,m_N` and positions in $`\mathbb R^d`, the
_total angular momentum about the fixed Cartesian origin_ is


$$`L_{\mathrm{tot}}:D\to\Lambda^2(\mathbb R^d),\qquad
L_{\mathrm{tot}}\bigl((t,(q,v_q))\bigr):=\sum_i q_i\wedge(m_i v_i).`



:::aocm_links
[Paper, p. 43](/../output/pdf/aocm.pdf#page=43) · {bpref "lean:AOCM.Particles.Model.angularMomentum"}[`Particles.Model.angularMomentum`]
:::
::::

:::aocm_block "Remark" "" "" ""
In oriented Euclidean three-space, identifying bivectors with axial
vectors gives the familiar cross-product expression for angular
momentum. The exterior product also applies in other finite dimensions.
:::

::::aocm_block "Theorem" "7.12" "Angular-momentum balance" "paper-7-12"
Let $`\mathcal M_F` be a Newtonian particle model with $`N`
particles in $`\mathbb R^d`, domain $`D`, masses $`m=(m_i)_{i=1}^N`,
and a reciprocal, central interaction decomposition
$`f_i=f_i^{\mathrm{ext}}+\sum_{j\ne i}f_{ij}`.
For every nonempty open interval $`I\subseteq\mathbb R`,
$`\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)`, and $`t\in I`,


$$`\frac{d}{dt}(L_{\mathrm{tot}}\circ\ell_\gamma)(t)
 =\sum_i\gamma_i(t)\wedge f_i^{\mathrm{ext}}(\ell_\gamma(t)).`



:::aocm_links
[Paper, p. 43](/../output/pdf/aocm.pdf#page=43) · {bpref "lean:AOCM.Particles.Model.angularMomentum_balance"}[`Particles.Model.angularMomentum_balance`]
:::
::::

:::aocm_proof
At each $`t\in I`, the terms
$`\dot\gamma_i(t)\wedge(m_i\dot\gamma_i(t))` vanish. Differentiating
angular momentum therefore gives
$`\sum_i\gamma_i(t)\wedge f_i(\ell_\gamma(t))`.
For each pair $`i<j`, action–reaction gives the internal contribution


$$`\gamma_i(t)\wedge f_{ij}(\ell_\gamma(t))
+\gamma_j(t)\wedge f_{ji}(\ell_\gamma(t))
=(\gamma_i(t)-\gamma_j(t))\wedge f_{ij}(\ell_\gamma(t))=0.`


The last equality is centrality. Only external terms remain.
:::

:::aocm_block "Remark" "" "" ""
The right side is the total external torque about the fixed origin.
The proof uses centrality to cancel pair torques, in addition to
reciprocity of pair forces; see ([Feynman et al. 1963](/references/#cite-feynman1963force), §18–4).
Conservation requires the external torque to vanish as well.
:::

::::aocm_block "Theorem" "7.13" "Conservation of total angular momentum" "paper-7-13"
Let $`\mathcal M_F` be a Newtonian particle model with $`N`
particles in $`\mathbb R^d`, domain $`D`, masses $`m=(m_i)_{i=1}^N`,
and a reciprocal, central interaction decomposition
$`f_i=f_i^{\mathrm{ext}}+\sum_{j\ne i}f_{ij}`.
If


$$`\forall z=(t,(q,v_q))\in D,\qquad
\sum_i q_i\wedge f_i^{\mathrm{ext}}(z)=0,`


then, for every nonempty open interval $`I\subseteq\mathbb R` and
$`\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)`,
$`L_{\mathrm{tot}}\circ\ell_\gamma` is constant on $`I`.

:::aocm_links
[Paper, p. 43](/../output/pdf/aocm.pdf#page=43) · {bpref "lean:AOCM.Particles.Model.angularMomentum_conserved"}[`Particles.Model.angularMomentum_conserved`]
:::
::::

:::aocm_proof
Theorem [7.12](/chapter-7/#paper-7-12) gives zero derivative on the interval
of motion.
:::

# Angular momentum about a moving point
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "7.14" "Angular momentum about a reference-point history" "paper-7-14"
Let $`I\subseteq\mathbb R` be a nonempty open interval,
$`N,d\in\mathbb N_{\geq1}`, $`m\in(0,\infty)^N`,
$`\gamma\in C^2(I,(\mathbb R^d)^N)`, and $`b\in C^1(I,\mathbb R^d)`.
The _angular momentum of $`\gamma` with masses $`m`
about the reference-point history $`b`_ is


$$`L_{m,\gamma;b}:I\longrightarrow\Lambda^2(\mathbb R^d),\qquad
L_{m,\gamma;b}(t):=
\sum_{i=1}^N\bigl(\gamma_i(t)-b(t)\bigr)\wedge m_i\dot\gamma_i(t).`



:::aocm_links
[Paper, p. 44](/../output/pdf/aocm.pdf#page=44) · {bpref "lean:AOCM.Particles.angularMomentumAbout"}[`Particles.angularMomentumAbout`]
:::
::::

:::aocm_block "Remark" "" "" ""
Only the moment arms are referred to $`b`; the momenta retain their
original reference description. Replacing $`\dot\gamma_i` by
$`\dot\gamma_i-\dot b` defines a different angular observable.
Vandiver's moving-point calculation uses the former convention
([Vandiver 2011](/references/#cite-vandiver2011), Lecture 5, transcript pp. 13–16);
Tatum uses the latter ([Tatum ](/references/#cite-tatumclassical), Section 3.12, equation (3.12.2)).
A moving point supplies no rotating axes; all derivatives here use
fixed Cartesian components.
:::

::::aocm_block "Proposition" "7.15" "Angular-momentum balance (moving reference point)" "paper-7-15"
Let $`\mathcal M_F` be a Newtonian particle model with $`N`
particles in $`\mathbb R^d`, domain $`D`, masses $`m=(m_i)_{i=1}^N`,
and a reciprocal, central interaction decomposition
$`f_i=f_i^{\mathrm{ext}}+\sum_{j\ne i}f_{ij}`. Let
$`I\subseteq\mathbb R` be a nonempty open interval,
$`\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)`
and $`b\in C^1(I,\mathbb R^d)`.
For every $`t\in I`, with $`z=\ell_\gamma(t)`,


$$`\frac{d}{dt}L_{m,\gamma;b}(t)
=\sum_i\bigl(\gamma_i(t)-b(t)\bigr)\wedge f_i^{\mathrm{ext}}(z)
 -\dot b(t)\wedge p_{\mathrm{tot}}(z).`



:::aocm_links
[Paper, p. 44](/../output/pdf/aocm.pdf#page=44) · {bpref "lean:AOCM.Particles.Model.angularMomentumAbout_balance"}[`Particles.Model.angularMomentumAbout_balance`]
:::
::::

:::aocm_proof
The definition gives, along $`\gamma`,


$$`L_{m,\gamma;b}(t)
=L_{\mathrm{tot}}(z)-b(t)\wedge p_{\mathrm{tot}}(z).`


Differentiate and apply Theorems [7.7](/chapter-7/#paper-7-7)
and [7.12](/chapter-7/#paper-7-12). The terms involving the external
forces combine as
$`\sum_i\gamma_i(t)\wedge f_i^{\mathrm{ext}}(z)
-b(t)\wedge\sum_i f_i^{\mathrm{ext}}(z)`, giving the formula.
:::

:::aocm_block "Remark" "" "" ""
The sum is the external torque about $`b(t)`. The correction term
comes from the changing moment arms, not from an additional
interaction. A fixed reference point makes it vanish. More generally,
the usual torque equation holds exactly when
$`\dot b(t)\wedge p_{\mathrm{tot}}(\ell_\gamma(t))=0`.
The center of mass supplies an important case of this cancellation.
:::

::::aocm_block "Proposition" "7.16" "Angular-momentum balance about the center of mass" "paper-7-16"
Let $`\mathcal M_F` be a Newtonian particle model with $`N`
particles in $`\mathbb R^d`, domain $`D`, masses $`m=(m_i)_{i=1}^N`,
and a reciprocal, central interaction decomposition
$`f_i=f_i^{\mathrm{ext}}+\sum_{j\ne i}f_{ij}`. Let
$`I\subseteq\mathbb R` be a nonempty open interval,
$`\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)`,
and set $`b:=c\circ\gamma`, where $`c` is the center-of-mass map determined by $`m`.
For every $`t\in I`,


$$`\frac{d}{dt}L_{m,\gamma;b}(t)
=\sum_i\bigl(\gamma_i(t)-b(t)\bigr)
\wedge f_i^{\mathrm{ext}}(\ell_\gamma(t)).`



:::aocm_links
[Paper, p. 44](/../output/pdf/aocm.pdf#page=44) · {bpref "lean:AOCM.Particles.Model.angularMomentumAbout_center_balance"}[`Particles.Model.angularMomentumAbout_center_balance`]
:::
::::

:::aocm_proof
Put $`M:=\sum_i m_i>0`. Differentiating the center-of-mass formula
gives $`p_{\mathrm{tot}}(\ell_\gamma(t))=M\dot b(t)`.
Thus $`\dot b(t)\wedge p_{\mathrm{tot}}(\ell_\gamma(t))=0`, and
Proposition [7.15](/chapter-7/#paper-7-15) applies.
:::

:::aocm_block "Remark" "" "" ""
The center of mass may accelerate: the proposition requires no vanishing
external resultant. The same balance about the center of mass is
discussed in ([Vandiver 2011](/references/#cite-vandiver2011), Lecture 5, transcript pp. 15–16).
Its formulation uses the particle model's Cartesian moment
arms and center-of-mass map; these are not supplied by an arbitrary
configuration manifold. No rigidity assumption is needed.
:::

::::aocm_block "Example" "" "Angular momentum (moving reference point): zero torque without conservation" "paper-7-ex1"
Take the [Newtonian particle model](/chapter-7/#paper-7-1) with
$`N=1`, $`d=2`, $`m_1>0`, $`D=\mathbb R\times TQ`, and
$`f_1=f_1^{\mathrm{ext}}=0`. Let $`e_1,e_2` be the standard basis
of $`\mathbb R^2`. On $`I=\mathbb R`, let $`\gamma` be the motion specified by
$`\gamma_1(t)=t e_1`, and set $`b(t):=t e_2`.
For $`m=(m_1)`,


$$`L_{m,\gamma;b}(t)=m_1t\,e_1\wedge e_2,\qquad
\frac{d}{dt}L_{m,\gamma;b}(t)=m_1e_1\wedge e_2\ne0.`


The force and its torque about $`b(t)` vanish identically.
The derivative is exactly
$`-\dot b(t)\wedge p_{\mathrm{tot}}(\ell_\gamma(t))`.
Thus uniform motion of the reference point alone does not remove
the correction for the angular momentum defined above.

:::aocm_links
[Paper, p. 45](/../output/pdf/aocm.pdf#page=45) · {bpref "lean:AOCM.Particles.Examples.moving_origin"}[`Particles.Examples.moving_origin`]
:::
::::

# Center-of-mass and relative kinetic energy
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "7.17" "Center-of-mass velocity" "paper-7-17"
For a Newtonian particle model $`\mathcal M_F` on $`D`,
with masses $`m_1,\ldots,m_N` and positions in $`\mathbb R^d`, the
_center-of-mass velocity_ is the observable


$$`V_{\mathrm{cm}}:D\to\mathbb R^d,\qquad
V_{\mathrm{cm}}\bigl((t,(q,v_q))\bigr)
:=\frac{\sum_i m_i v_i}{\sum_i m_i}.`



:::aocm_links
[Paper, p. 45](/../output/pdf/aocm.pdf#page=45) · {bpref "lean:AOCM.Particles.Model.centerVelocity"}[`Particles.Model.centerVelocity`]
:::
::::

::::aocm_block "Definition" "7.18" "Center-of-mass kinetic energy" "paper-7-18"
For a Newtonian particle model $`\mathcal M_F` on $`D`,
with masses $`m_1,\ldots,m_N` and center-of-mass velocity
$`V_{\mathrm{cm}}:D\to\mathbb R^d`, the _center-of-mass kinetic energy_ is


$$`K_{\mathrm{cm}}:D\to\mathbb R,\qquad
K_{\mathrm{cm}}(z):=\frac12\left(\sum_i m_i\right)
\|V_{\mathrm{cm}}(z)\|^2.`



:::aocm_links
[Paper, p. 45](/../output/pdf/aocm.pdf#page=45) · {bpref "lean:AOCM.Particles.Model.centerKineticEnergy"}[`Particles.Model.centerKineticEnergy`]
:::
::::

::::aocm_block "Definition" "7.19" "Relative kinetic energy" "paper-7-19"
For a Newtonian particle model $`\mathcal M_F` on $`D`,
with masses $`m_1,\ldots,m_N` and center-of-mass velocity
$`V_{\mathrm{cm}}:D\to\mathbb R^d`, the _relative kinetic energy_ is


$$`K_{\mathrm{rel}}:D\to\mathbb R,\qquad
K_{\mathrm{rel}}(z):=\frac12\sum_i m_i
\|v_i-V_{\mathrm{cm}}(z)\|^2,
\quad z=(t,(q,v_q))\in D.`



:::aocm_links
[Paper, p. 45](/../output/pdf/aocm.pdf#page=45) · {bpref "lean:AOCM.Particles.Model.relativeKineticEnergy"}[`Particles.Model.relativeKineticEnergy`]
:::
::::

:::aocm_block "Remark" "" "" ""
For an admissible history $`\gamma\in\operatorname{Adm}_D(I)`,
$`V_{\mathrm{cm}}\circ\ell_\gamma=(c\circ\gamma)'`.
Subtracting this common velocity retains motion about the center
of mass, including rotation and deformation. The axes remain
parallel to the fixed Cartesian axes. This is a translation of
the description; no rigid-body assumption is imposed.
:::

::::aocm_block "Theorem" "7.20" "König's theorem" "paper-7-20"
Let $`\mathcal M_F=(Q,D,g,\nabla^0,F)` be a Newtonian particle model.
Then


$$`K_g=K_{\mathrm{cm}}+K_{\mathrm{rel}}\qquad\text{on }D.`



:::aocm_links
[Paper, p. 46](/../output/pdf/aocm.pdf#page=46) · {bpref "lean:AOCM.Particles.Model.konig"}[`Particles.Model.konig`]
:::
::::

:::aocm_proof
At each $`z=(t,(q,v_q))\in D`,


$$`\sum_i m_i\bigl(v_i-V_{\mathrm{cm}}(z)\bigr)=0.`


Expand each squared norm in


$$`2K_g(z)=\sum_i m_i
\bigl\|V_{\mathrm{cm}}(z)+(v_i-V_{\mathrm{cm}}(z))\bigr\|^2.`


The cross terms vanish by the preceding identity; the remaining
terms are $`2K_{\mathrm{cm}}(z)+2K_{\mathrm{rel}}(z)`.
:::

:::aocm_block "Remark" "" "" ""
This is the classical decomposition known as K\"onig's theorem;
see ([Tong ](/references/#cite-tongdynamics), Section 1.3.2, equation (1.23)).
It is an identity in the masses and velocities. Action–reaction,
centrality, and conservation assumptions are unnecessary.
Force hypotheses enter when these energies are differentiated
along motions.
:::

::::aocm_block "Proposition" "7.21" "Center-of-mass kinetic-energy balance" "paper-7-21"
Let $`\mathcal M_F` be a Newtonian particle model with $`N`
particles in $`\mathbb R^d`, domain $`D`, masses $`m=(m_i)_{i=1}^N`,
and a reciprocal interaction decomposition
$`f_i=f_i^{\mathrm{ext}}+\sum_{j\ne i}f_{ij}`.
For every nonempty open interval $`I\subseteq\mathbb R`,
$`\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)`, and $`t\in I`,


$$`\frac{d}{dt}(K_{\mathrm{cm}}\circ\ell_\gamma)(t)
=\left\langle\sum_i f_i^{\mathrm{ext}}(\ell_\gamma(t)),
V_{\mathrm{cm}}(\ell_\gamma(t))\right\rangle.`



:::aocm_links
[Paper, p. 46](/../output/pdf/aocm.pdf#page=46) · {bpref "lean:AOCM.Particles.Model.centerKineticEnergy_balance"}[`Particles.Model.centerKineticEnergy_balance`]
:::
::::

:::aocm_proof
Since $`p_{\mathrm{tot}}=(\sum_i m_i)V_{\mathrm{cm}}`,
Theorem [7.7](/chapter-7/#paper-7-7) gives


$$`\left(\sum_i m_i\right)(V_{\mathrm{cm}}\circ\ell_\gamma)'(t)
=\sum_i f_i^{\mathrm{ext}}(\ell_\gamma(t)).`


Differentiate the defining squared norm of $`K_{\mathrm{cm}}`.
:::

::::aocm_block "Proposition" "7.22" "Relative kinetic-energy balance" "paper-7-22"
Let $`\mathcal M_F` be a Newtonian particle model with $`N`
particles in $`\mathbb R^d`, domain $`D`, masses $`m=(m_i)_{i=1}^N`,
and a reciprocal interaction decomposition
$`f_i=f_i^{\mathrm{ext}}+\sum_{j\ne i}f_{ij}`.
For every nonempty open interval $`I\subseteq\mathbb R`,
$`\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)`, and $`t\in I`,
with $`z=\ell_\gamma(t)`,


$$`\begin{aligned}
\frac{d}{dt}(K_{\mathrm{rel}}\circ\ell_\gamma)(t)
={}&\sum_i\left\langle f_i^{\mathrm{ext}}(z),
\dot\gamma_i(t)-V_{\mathrm{cm}}(z)\right\rangle\\
&+\sum_{i<j}\left\langle f_{ij}(z),
\dot\gamma_i(t)-\dot\gamma_j(t)\right\rangle.
\end{aligned}`



:::aocm_links
[Paper, p. 47](/../output/pdf/aocm.pdf#page=47) · {bpref "lean:AOCM.Particles.Model.relativeKineticEnergy_balance"}[`Particles.Model.relativeKineticEnergy_balance`]
:::
::::

:::aocm_proof
The terms containing $`(V_{\mathrm{cm}}\circ\ell_\gamma)'(t)`
cancel because
$`\sum_i m_i(\dot\gamma_i(t)-V_{\mathrm{cm}}(z))=0`. Thus


$$`\frac{d}{dt}(K_{\mathrm{rel}}\circ\ell_\gamma)(t)
=\sum_i\left\langle f_i(z),
\dot\gamma_i(t)-V_{\mathrm{cm}}(z)\right\rangle`


by Proposition [7.2](/chapter-7/#paper-7-2). Substitute the interaction
decomposition. Each internal pair contributes
$`\langle f_{ij}(z),\dot\gamma_i(t)-\dot\gamma_j(t)\rangle`
by action–reaction, giving the stated formula.
:::

:::aocm_block "Remark" "" "" ""
Equal-and-opposite forces cancel as vectors, but their powers are
evaluated on different velocities. The surviving pair power can
change relative kinetic energy even when the external resultant
vanishes. Centrality does not in general remove this term.
The distinction between internal force cancellation and internal work
also appears in ([Tong ](/references/#cite-tongdynamics), Section 1.3.2, equation (1.24)).
:::

::::aocm_block "Example" "" "Internal damping: momentum conservation with kinetic-energy loss" "paper-7-ex2"
Take $`N=2`, $`d=1`, $`m_1=m_2=m>0`,
$`D=\mathbb R\times T\mathbb R^2`, and a constant $`b>0`. Prescribe


$$`f_1^{\mathrm{ext}}=f_2^{\mathrm{ext}}=0,\qquad
f_{12}\bigl((t,(q,v_q))\bigr):=-b(v_1-v_2),\qquad
f_{21}:=-f_{12}.`


Set $`f_1:=f_{12}` and $`f_2:=f_{21}`. These smooth resultant
laws determine a Newtonian particle model $`\mathcal M_F`,
with the displayed reciprocal and central interaction decomposition.
For every nonempty open interval $`I\subseteq\mathbb R` and
$`\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)`,
Theorem [7.7](/chapter-7/#paper-7-7) and
Proposition [7.22](/chapter-7/#paper-7-22) give


$$`\begin{aligned}
\frac{d}{dt}(p_{\mathrm{tot}}\circ\ell_\gamma)(t)&=0,\\
\frac{d}{dt}(K_{\mathrm{rel}}\circ\ell_\gamma)(t)
&=-b\bigl(\dot\gamma_1(t)-\dot\gamma_2(t)\bigr)^2.
\end{aligned}`


Thus momentum conservation permits relative kinetic-energy loss.

:::aocm_links
[Paper, p. 47](/../output/pdf/aocm.pdf#page=47) · {bpref "lean:AOCM.Particles.Examples.internal_damping"}[`Particles.Examples.internal_damping`]
:::
::::

# Internal actuation and center-of-mass motion
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Theorem" "7.23" "No internal propulsion: uniform center-of-mass motion" "paper-7-23"
Let $`\mathcal M_F` be a Newtonian particle model with $`N`
particles in $`\mathbb R^d`, domain $`D`, masses $`m=(m_i)_{i=1}^N`,
and a reciprocal interaction decomposition
$`f_i=f_i^{\mathrm{ext}}+\sum_{j\ne i}f_{ij}`.
Assume $`\sum_{i=1}^N f_i^{\mathrm{ext}}=0` on $`D`.
For every nonempty open interval $`I\subseteq\mathbb R` and
$`\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)`,


$$`\forall s,t\in I,\qquad
(c\circ\gamma)(t)
=(c\circ\gamma)(s)+(t-s)V_{\mathrm{cm}}(\ell_\gamma(s)).`



:::aocm_links
[Paper, p. 48](/../output/pdf/aocm.pdf#page=48) · {bpref "lean:AOCM.Particles.Model.centerOfMass_affine"}[`Particles.Model.centerOfMass_affine`]
:::
::::

:::aocm_proof
Theorem [7.7](/chapter-7/#paper-7-7) makes
$`p_{\mathrm{tot}}\circ\ell_\gamma` constant.
Since $`M:=\sum_i m_i>0` and


$$`(c\circ\gamma)'=V_{\mathrm{cm}}\circ\ell_\gamma
=\frac{p_{\mathrm{tot}}\circ\ell_\gamma}{M},`


integration between $`s` and $`t` gives the identity.
:::

:::aocm_block "Remark" "" "" ""
If the total momentum vanishes at one time in $`I`, the center of
mass remains fixed. Internal actuation may change the configuration, orientation,
or relative kinetic energy, but cannot change this whole-system
motion. Individual parts may still move. This is the isolated-system
consequence of Newton's Corollary IV to the laws of motion
([Newton 1846](/references/#cite-newton1846)); Feynman illustrates it by people moving inside a
spaceship ([Feynman et al. 1963](/references/#cite-feynman1963force), §18–1).
The hypotheses concern a fixed collection of constant-mass particles
with reciprocal internal forces. A support can supply an external
reaction even when it does no work; expelled matter or an omitted
field can carry momentum. Such exchanges must be included before
applying the theorem.
:::
