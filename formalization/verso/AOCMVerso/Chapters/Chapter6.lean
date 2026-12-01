import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#doc (Manual) "6. Energy" =>
%%%
tag := "chapter-6"
file := "chapter-6"
htmlSplit := .never
number := false
%%%

# First integrals and dissipation
%%%
number := false
htmlSplit := .never
%%%

:::aocm_block "Notation" "" "Differentiation along a field" "not-field-derivative"
For a vector field $`X` on a smooth manifold $`M` and
$`H\in C^1(M,\mathbb R)`, write


$$`(XH)(x):=dH_x[X(x)]\qquad(x\in M).`


:::

::::aocm_block "Definition" "6.1" "First integral" "paper-6-1"
Let $`\mathscr E=(S,D,\Gamma)` be an evolution model.
A function $`H\in C^1(D,\mathbb R)` is called a _first integral of $`\mathscr E`_
if and only if


$$`\forall z\in D,\qquad (\Gamma H)(z)=0.`



:::aocm_links
[Paper, p. 34](/../output/pdf/aocm.pdf#page=34) · {bpref "lean:AOCM.EvolutionField.IsFirstIntegral"}[`EvolutionField.IsFirstIntegral`] · {bpref "lean:AOCM.EvolutionField.observableRate"}[`EvolutionField.observableRate`] · {bpref "lean:AOCM.EvolutionModel.IsFirstIntegral"}[`EvolutionModel.IsFirstIntegral`] · {bpref "lean:AOCM.EvolutionModel.observableRate"}[`EvolutionModel.observableRate`]
:::
::::

::::aocm_block "Proposition" "6.2" "Characterization of first integrals" "paper-6-2"
Let $`\mathscr E=(S,D,\Gamma)` be an evolution model and
$`H\in C^1(D,\mathbb R)`. Then


$$`\begin{aligned}
\Gamma H=0\quad\Longleftrightarrow\quad
&\forall I\subseteq\mathbb R\text{ nonempty open interval},\\
&\forall\eta\in\operatorname{Mot}_{\mathscr E}(I),\quad
H\circ\eta\text{ is constant}.
\end{aligned}`



:::aocm_links
[Paper, p. 34](/../output/pdf/aocm.pdf#page=34) · {bpref "lean:AOCM.EvolutionModel.firstIntegral_iff_constant_on_motions"}[`EvolutionModel.firstIntegral_iff_constant_on_motions`] · {bpref "lean:AOCM.EvolutionModel.observableRate_on_motion"}[`EvolutionModel.observableRate_on_motion`] · {bpref "lean:AOCM.TimeInterval.scalarDeriv_zero_iff_constant"}[`TimeInterval.scalarDeriv_zero_iff_constant`] · {bpref "lean:AOCM.EvolutionModel.firstIntegral_constant_on_motion"}[`EvolutionModel.firstIntegral_constant_on_motion`]
:::
::::

:::aocm_proof
Along an evolution motion $`\eta`, the chain rule gives
$`(H\circ\eta)'=(\Gamma H)\circ\eta`.
The forward implication follows on each interval of motion.
For the converse, local existence supplies a motion through each
$`z\in D`; evaluate the identity at its initial time.
:::

::::aocm_block "Proposition" "6.3" "Dissipation: energy-return obstruction" "paper-6-3"
Let $`\mathscr E=(S,D,\Gamma)` be an evolution model,
$`H\in C^1(D,\mathbb R)`, and $`\delta\in C^0(D,\mathbb R)`. Suppose that


$$`\forall z\in D,\qquad
(\Gamma H)(z)=-\delta(z),\qquad \delta(z)\geq0.`


For every nonempty open interval $`I\subseteq\mathbb R`,
$`\eta\in\operatorname{Mot}_{\mathscr E}(I)`, and
$`a,b\in I` with $`a<b`,


$$`H(\eta(a))=H(\eta(b))
\quad\Longrightarrow\quad
\forall u\in[a,b],\qquad \delta(\eta(u))=0.`



:::aocm_links
[Paper, p. 34](/../output/pdf/aocm.pdf#page=34) · {bpref "lean:AOCM.EvolutionModel.dissipation_zero_on_Icc_of_energy_eq"}[`EvolutionModel.dissipation_zero_on_Icc_of_energy_eq`]
:::
::::

:::aocm_proof
Set $`h:=H\circ\eta`. The chain rule gives
$`h'=-\delta\circ\eta\leq0`, so $`h` is nonincreasing.
Equal endpoint values force $`h` to be constant on $`[a,b]`.
Thus $`\delta\circ\eta=0` on $`(a,b)`, and continuity extends
this equality to the endpoints.
:::

:::aocm_block "Remark" "" "" ""
The first-integral criterion and the energy-return obstruction concern
an evolution model and scalar observables. They apply to tangent,
cotangent, and other state manifolds.
:::

:::aocm_block "Remark" "" "" ""
In Proposition [6.3](/chapter-6/#paper-6-3), when $`H` represents energy,
$`\delta` is its loss per unit time. Zero loss does not imply a
constant state: a conservative oscillator has zero loss while it
moves. A conclusion about rest requires a further hypothesis relating
loss to the recorded velocity, as in
Theorem [6.12](/chapter-6/#paper-6-12).
:::

# Power and kinetic energy
%%%
number := false
htmlSplit := .never
%%%

:::aocm_block "Notation" "" "Covariant derivative of a metric" "conv-metric-differentiation"
For a smooth covariant $`2`-tensor $`g` and an affine connection
$`\nabla` on a smooth manifold $`Q`, write


$$`(\nabla_Xg)(Y,Z)
 :=X(g(Y,Z))-g(\nabla_XY,Z)-g(Y,\nabla_XZ)`


for smooth vector fields $`X,Y,Z`. Its value at a point depends
only on the three tangent vectors there
([Lee 2018](/references/#cite-lee2018riemannian), Chapter 4).
:::

::::aocm_block "Definition" "6.4" "Metric compatibility" "paper-6-4"
Let $`Q` be a configuration manifold, $`g` a mass metric on $`Q`,
and $`\nabla` a reference connection on $`Q`.
The connection $`\nabla` is _metrically compatible with $`g`_
if and only if
$`\nabla g=0`.

:::aocm_links
[Paper, p. 35](/../output/pdf/aocm.pdf#page=35) · {bpref "lean:AOCM.ReferenceConnection.IsMetricCompatible"}[`ReferenceConnection.IsMetricCompatible`]
:::
::::

:::aocm_block "Remark" "" "" ""
Compatibility means that the connection's parallel transport preserves
the metric pairing. Since reference connections are torsion-free,
this condition selects the Levi–Civita connection of $`g`
([Lee 2018](/references/#cite-lee2018riemannian), Chapter 5). It is an additional restriction
on the model, used in the work–kinetic-energy balance below.
:::

::::aocm_block "Definition" "6.5" "Kinetic energy" "paper-6-5"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q`
an evolution domain, and $`g` a mass metric on $`Q`.
The _kinetic energy of $`g` on $`D`_ is the function


$$`K_g:D\to\mathbb R,\qquad K_g\bigl((t,(q,v_q))\bigr):=\tfrac12g_q(v_q,v_q).`



:::aocm_links
[Paper, p. 35](/../output/pdf/aocm.pdf#page=35) · {bpref "lean:AOCM.MassMetric.kineticEnergy"}[`MassMetric.kineticEnergy`] · {bpref "lean:AOCM.MassMetric.kineticEnergy_smooth"}[`MassMetric.kineticEnergy_smooth`] · {bpref "lean:AOCM.MassMetric.kineticEnergy_nonnegative"}[`MassMetric.kineticEnergy_nonnegative`] · {bpref "lean:AOCM.MassMetric.kineticEnergy_eq_zero_iff"}[`MassMetric.kineticEnergy_eq_zero_iff`]
:::
::::

::::aocm_block "Definition" "6.6" "Power" "paper-6-6"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q`
an evolution domain, and $`F\in\operatorname{Force}^1(D)`.
The _power of $`F` on $`D`_ is the function


$$`P_F:D\to\mathbb R,\qquad P_F\bigl((t,(q,v_q))\bigr):=F\bigl((t,(q,v_q))\bigr)[v_q].`



:::aocm_links
[Paper, p. 35](/../output/pdf/aocm.pdf#page=35) · {bpref "lean:AOCM.GeneralizedForceLaw.power"}[`GeneralizedForceLaw.power`] · {bpref "lean:AOCM.GeneralizedForceLaw.power_contMDiff"}[`GeneralizedForceLaw.power_contMDiff`] · {bpref "lean:AOCM.GeneralizedForceLaw.power_alongHistory"}[`GeneralizedForceLaw.power_alongHistory`]
:::
::::

::::aocm_block "Theorem" "6.7" "Work–energy theorem (differential form)" "paper-6-7"
Let $`\mathcal M_F=(Q,D,g,\nabla,F)` be a Newtonian model, and set
$`\Gamma:=\Gamma_{g,\nabla,F}`. If $`\nabla g=0`, then


$$`\Gamma K_g=P_F.`


Equivalently, for every nonempty open interval $`I\subseteq\mathbb R`, every
$`\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)`, and every
$`t\in I`,


$$`\frac{d}{dt}(K_g\circ\ell_\gamma)(t)
 =F(\ell_\gamma(t))[\dot\gamma(t)].`



:::aocm_links
[Paper, p. 35](/../output/pdf/aocm.pdf#page=35) · {bpref "lean:AOCM.MassMetric.work_energy"}[`MassMetric.work_energy`] · {bpref "lean:AOCM.MassMetric.work_energy_on_motion"}[`MassMetric.work_energy_on_motion`]
:::
::::

:::aocm_proof
Let $`\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)`.
Metric compatibility and the physical law give


$$`\frac{d}{dt}\frac12g_{\gamma(t)}(\dot\gamma(t),\dot\gamma(t))
 =g_{\gamma(t)}(A_{\nabla,\gamma}(t),\dot\gamma(t))
 =F(\ell_\gamma(t))[\dot\gamma(t)].`


Every admitted state lies on some local configuration motion by
Theorem [2.10](/chapter-2/#paper-2-10) and the native-motion correspondence
in Proposition [4.18](/chapter-4/#paper-4-18), so this identity
also holds pointwise on $`D`.
:::

:::aocm_block "Remark" "" "" ""
The left side measures the change in kinetic energy; the right side
is the rate at which the force does work. The Cartesian identity is
derived in ([Feynman et al. 1963](/references/#cite-feynman1963force), §13–1); an autonomous geometric
form appears in ([Muñoz Díaz 2008](/references/#cite-munozdiaz2008), Section 2, equation (24)), after
reversing his force-form sign. Metric compatibility ensures
that the reference comparison of velocities preserves their
mass-weighted inner products. Without it, an additional term appears;
Proposition [A.9](/chapter-a/#paper-A-9) records that term.
:::

# Potentials and mechanical energy
%%%
number := false
htmlSplit := .never
%%%

:::aocm_block "Notation" "" "Derivatives on time slices" "conv-time-slice-derivatives"
Let $`M` be a smooth manifold, $`B\subseteq\mathbb R\times M` open,
and $`U\in C^2(B,\mathbb R)`. Put
$`B_t:=\{q\in M:(t,q)\in B\}` and $`U_t(q):=U((t,q))`. Write


$$`d_MU((t,q)):=d(U_t)_q\in T_q^*M,\qquad
\partial_tU((t,q)):=\left.\frac{d}{ds}\right|_{s=t}U((s,q)).`


Both derivatives use the respective open slices of $`B`.
For $`M=Q`, the spatial differential is $`d_QU`.
:::

::::aocm_block "Definition" "6.8" "Potential decomposition" "paper-6-8"
Let $`Q` be a configuration manifold, $`D\subseteq\mathcal E_Q`
an evolution domain, and $`F\in\operatorname{Force}^1(D)`.
Let $`B\subseteq\mathbb R\times Q` be open, with $`(t,q)\in B` for every
$`(t,(q,v_q))\in D`.
A pair $`(U,F_{\mathrm r})\in
C^2(B,\mathbb R)\times\operatorname{Force}^1(D)`
is called a _potential decomposition of $`F` on $`B`_ if and only if


$$`\forall(t,(q,v_q))\in D,\qquad
F\bigl((t,(q,v_q))\bigr)=-d_QU\bigl((t,q)\bigr)+F_{\mathrm r}\bigl((t,(q,v_q))\bigr).`



:::aocm_links
[Paper, p. 36](/../output/pdf/aocm.pdf#page=36) · {bpref "lean:AOCM.PotentialDomain"}[`PotentialDomain`] · {bpref "lean:AOCM.PotentialDomain.Covers"}[`PotentialDomain.Covers`] · {bpref "lean:AOCM.PotentialOn"}[`PotentialOn`] · {bpref "lean:AOCM.PotentialDecompositionOn"}[`PotentialDecompositionOn`] · {bpref "lean:AOCM.DomainPotential.timeDerivative"}[`DomainPotential.timeDerivative`] · {bpref "lean:AOCM.DomainPotential.configurationDifferential"}[`DomainPotential.configurationDifferential`] · {bpref "lean:AOCM.DomainPotential.rate_onStates"}[`DomainPotential.rate_onStates`]
:::
::::

:::aocm_block "Remark" "" "" ""
The residual force records what remains after a chosen potential force
is separated out. The choice $`U=0,\ F_{\mathrm r}=F` always gives a
decomposition. Requiring $`F_{\mathrm r}=0` instead asks whether one
potential accounts for the entire force. These choices specify the
decomposition; their energy consequences are given below.
:::

:::aocm_block "Remark" "" "" ""
The potential need only be defined on the admitted time–configuration
domain $`B`. A collision singularity outside $`B` imposes no extension
requirement. Taking $`B=\mathbb R\times Q` recovers a potential defined at every
time and configuration.
:::

:::aocm_block "Remark" "" "" ""
For a potential decomposition, one function on $`B` is required;
potentials on separate coordinate neighborhoods need not combine into it.
Representing an entire smooth force on $`D=\mathbb R\times TQ`
that depends only on $`q` by a global scalar potential requires
zero work around every closed configuration path; local differential
conditions alone do not ensure this
([Wendl 2022](/references/#cite-wendl2022), Section 13.2, Lemma 13.15).
For example, a constant tangential drive of strength $`c\neq0` on the
unit circle does work $`2\pi c` over one revolution. Its local angle
potentials $`-c\theta` do not define a single-valued potential on the circle.
This is an obstruction to a global scalar potential, distinct from
the inverse Lagrangian problem discussed after
Theorem [4.13](/chapter-4/#paper-4-13).
:::

::::aocm_block "Definition" "6.9" "Mechanical energy" "paper-6-9"
Let $`\mathcal M_F=(Q,D,g,\nabla,F)` be a Newtonian model,
$`B\subseteq\mathbb R\times Q` an open set, and $`(U,F_{\mathrm r})` a potential
decomposition of $`F` on $`B`.
The _mechanical energy of $`\mathcal M_F` relative to $`U`_ is
the function


$$`E:D\to\mathbb R,\qquad E\bigl((t,(q,v_q))\bigr):=K_g\bigl((t,(q,v_q))\bigr)+U\bigl((t,q)\bigr).`



:::aocm_links
[Paper, p. 36](/../output/pdf/aocm.pdf#page=36) · {bpref "lean:AOCM.PotentialDecompositionOn.mechanicalEnergy"}[`PotentialDecompositionOn.mechanicalEnergy`] · {bpref "lean:AOCM.PotentialDecompositionOn.mechanicalEnergy_contMDiff"}[`PotentialDecompositionOn.mechanicalEnergy_contMDiff`]
:::
::::

::::aocm_block "Proposition" "6.10" "Mechanical-energy balance" "paper-6-10"
Let $`\mathcal M_F=(Q,D,g,\nabla,F)` be a Newtonian model, and set
$`\Gamma:=\Gamma_{g,\nabla,F}`.
Let $`B\subseteq\mathbb R\times Q` be open, $`(U,F_{\mathrm r})` a potential
decomposition of $`F` on $`B`, and let $`E:D\to\mathbb R` be the mechanical
energy of $`\mathcal M_F` relative to $`U`.
If $`\nabla g=0`, then
for every $`z=(t,(q,v_q))\in D`,


$$`(\Gamma E)(z)
 =\partial_t U\bigl((t,q)\bigr)+F_{\mathrm r}(z)[v_q].`



:::aocm_links
[Paper, p. 37](/../output/pdf/aocm.pdf#page=37) · {bpref "lean:AOCM.PotentialDecompositionOn.mechanicalEnergy_balance"}[`PotentialDecompositionOn.mechanicalEnergy_balance`]
:::
::::

:::aocm_proof
Let $`\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)`. Along this motion,


$$`\frac{d}{dt}U\bigl((t,\gamma(t))\bigr)
 =\partial_tU\bigl((t,\gamma(t))\bigr)+d_QU\bigl((t,\gamma(t))\bigr)[\dot\gamma(t)].`


Add this identity to Theorem [6.7](/chapter-6/#paper-6-7); the
potential-force terms cancel. Every admitted state lies on some local motion,
proving the displayed identity on $`D`.
:::

::::aocm_block "Theorem" "6.11" "Conservation of mechanical energy" "paper-6-11"
Let $`\mathcal M_F=(Q,D,g,\nabla,F)` be a Newtonian model, and set
$`\Gamma:=\Gamma_{g,\nabla,F}`.
Let $`B\subseteq\mathbb R\times Q` be open, $`(U,F_{\mathrm r})` a potential
decomposition of $`F` on $`B`, and let $`E:D\to\mathbb R` be the mechanical
energy of $`\mathcal M_F` relative to $`U`. Then


$$`\nabla g=0,\qquad \partial_tU=0,\qquad F_{\mathrm r}=0
\quad\Longrightarrow\quad E\text{ is a first integral of }\mathscr E_{\mathcal M_F}.`



:::aocm_links
[Paper, p. 37](/../output/pdf/aocm.pdf#page=37) · {bpref "lean:AOCM.PotentialDecompositionOn.mechanicalEnergy_conserved"}[`PotentialDecompositionOn.mechanicalEnergy_conserved`]
:::
::::

:::aocm_proof
Proposition [6.10](/chapter-6/#paper-6-10) gives $`\Gamma E=0`.
:::

:::aocm_block "Remark" "" "" ""
For smooth time-independent potential forces and the Levi–Civita
connection, this is the conservation theorem presented by
Mu\ noz-Lecanda ([Muñoz-Lecanda 2021](/references/#cite-munozlecanda2021), Section 2.3, Theorem 2).
The stated hypotheses are sufficient. With $`\partial_tU=0`, a
nonzero residual force also preserves energy if its power vanishes.
In general, conservation requires the two terms in the preceding
balance to sum to zero.
:::

# Strict dissipation and periodic motion
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Theorem" "6.12" "Strict dissipation: energy-return obstruction" "paper-6-12"
Let $`Q` be a configuration manifold and $`\mathscr E=(TQ,D,\Gamma)`
an evolution model with $`\Gamma\in\operatorname{SODE}^1(D)`,
$`E\in C^1(D,\mathbb R)`, and $`\delta\in C^0(D,\mathbb R)`.
Suppose that, for every
$`z=(t,(q,v_q))\in D`,


$$`(\Gamma E)(z)=-\delta(z),\qquad
\delta(z)\geq0,\qquad
\delta(z)=0\ \Longrightarrow\ v_q=0.`


For every nonempty open interval $`I\subseteq\mathbb R`,
$`\gamma\in\operatorname{Mot}_{\mathscr E,Q}(I)`, and
$`a,b\in I` with $`a<b`,


$$`E(\ell_\gamma(a))=E(\ell_\gamma(b))
\quad\Longrightarrow\quad
\forall u\in[a,b],\qquad \gamma(u)=\gamma(a).`



:::aocm_links
[Paper, p. 37](/../output/pdf/aocm.pdf#page=37) · {bpref "lean:AOCM.SecondOrderField.configuration_constant_on_Icc_of_energy_eq"}[`SecondOrderField.configuration_constant_on_Icc_of_energy_eq`]
:::
::::

:::aocm_proof
Proposition [2.15](/chapter-2/#paper-2-15) makes
$`\ell_\gamma` an evolution motion. Apply
Proposition [6.3](/chapter-6/#paper-6-3) with $`H=E` to obtain
$`\delta\circ\ell_\gamma=0` on $`[a,b]`.
The strictness hypothesis gives $`\dot\gamma=0` there.
A differentiable manifold-valued curve with zero velocity is constant
on an interval, as follows in charts and then by connectedness.
:::

:::aocm_block "Remark" "" "" ""
The function $`\delta` is the rate of energy loss. Strictness here
means positive loss whenever the configuration is moving; it allows
zero instantaneous loss at a turning point. For mechanical energy with metric compatibility,
Proposition [6.10](/chapter-6/#paper-6-10) supplies the balance when
$`\partial_tU=0` and the residual force has power $`-\delta`.
No lower energy bound or long-time existence assumption is used.
The conclusion concerns the specified finite segment.
:::

::::aocm_block "Theorem" "6.13" "No nonconstant periodic motion under strict dissipation" "paper-6-13"
Let $`Q` be a configuration manifold, $`\mathscr E=(TQ,D,\Gamma)`
an evolution model with $`\Gamma\in\operatorname{SODE}^1(D)`,
$`E\in C^1(D,\mathbb R)`, and $`\delta\in C^0(D,\mathbb R)`. Assume


$$`\forall z=(t,(q,v_q))\in D,\qquad
(\Gamma E)(z)=-\delta(z),\quad
\delta(z)\geq0,\quad
\delta(z)=0\Longrightarrow v_q=0.`


Let $`\overline E:TQ\to\mathbb R` satisfy


$$`\forall(t,(q,v_q))\in D,\qquad
E\bigl((t,(q,v_q))\bigr)=\overline E\bigl((q,v_q)\bigr).`


For every $`\gamma\in\operatorname{Mot}_{\mathscr E,Q}(\mathbb R)`,


$$`\left[\exists T>0\ \forall t\in\mathbb R,\quad
\bigl(\gamma(t+T),\dot\gamma(t+T)\bigr)
 =\bigl(\gamma(t),\dot\gamma(t)\bigr)\right]
\quad\Longrightarrow\quad \gamma\text{ is constant}.`



:::aocm_links
[Paper, p. 38](/../output/pdf/aocm.pdf#page=38) · {bpref "lean:AOCM.SecondOrderField.configuration_constant_of_periodic_state_of_factorization"}[`SecondOrderField.configuration_constant_of_periodic_state_of_factorization`]
:::
::::

:::aocm_proof
Fix such a period $`T`. The assumed factorization of $`E` gives
equal energies at $`t` and $`t+T`, for every $`t\in\mathbb R`.
Theorem [6.12](/chapter-6/#paper-6-12) makes $`\gamma` constant on
each $`[t,t+T]`. These segments imply local constancy on $`\mathbb R`,
hence constancy.
:::

:::aocm_block "Remark" "" "" ""
The theorem concerns recurrence of $`(q,v_q)`; the clock component
of $`(t,(q,v_q))` cannot recur. Its strict-loss hypothesis excludes
undamped directions and need not hold for a driven oscillator, whose
drive can replace the lost energy ([Feynman et al. 1963](/references/#cite-feynman1963force), §23–2).
:::

# Finite-interval work
%%%
number := false
htmlSplit := .never
%%%

::::aocm_block "Definition" "6.14" "Work of a power observable" "paper-6-14"
Let $`\mathscr E=(S,D,\Gamma)` be an evolution model,
$`P\in C^0(D,\mathbb R)`, $`I\subseteq\mathbb R` a nonempty open interval,
and $`\eta\in\operatorname{Mot}_{\mathscr E}(I)`.
For $`a,b\in I` with $`a<b`, the _work of $`P` along
$`\eta` on $`[a,b]`_ is


$$`\mathcal W_P[\eta;a,b]:=\int_a^b P(\eta(t))\,dt.`



:::aocm_links
[Paper, p. 38](/../output/pdf/aocm.pdf#page=38) · {bpref "lean:AOCM.EvolutionModel.work"}[`EvolutionModel.work`]
:::
::::

::::aocm_block "Theorem" "6.15" "Work–energy balance (integral form)" "paper-6-15"
Let $`\mathscr E=(S,D,\Gamma)` be an evolution model,
$`H\in C^1(D,\mathbb R)`, and
$`P_{\mathrm{in}},P_{\mathrm{out}},\delta\in C^0(D,\mathbb R)`. Assume


$$`\Gamma H=P_{\mathrm{in}}-P_{\mathrm{out}}-\delta.`


For every nonempty open interval $`I\subseteq\mathbb R`,
$`\eta\in\operatorname{Mot}_{\mathscr E}(I)`, and
$`a,b\in I` with $`a<b`,


$$`\mathcal W_{P_{\mathrm{out}}}[\eta;a,b]
 =\mathcal W_{P_{\mathrm{in}}}[\eta;a,b]
  +H(\eta(a))-H(\eta(b))-\mathcal W_\delta[\eta;a,b].`



:::aocm_links
[Paper, p. 38](/../output/pdf/aocm.pdf#page=38) · {bpref "lean:AOCM.EvolutionModel.work_balance"}[`EvolutionModel.work_balance`]
:::
::::

:::aocm_proof
The chain rule gives
$`(H\circ\eta)'=(P_{\mathrm{in}}-P_{\mathrm{out}}-\delta)\circ\eta`.
Integrate on $`[a,b]`, apply the fundamental theorem of calculus,
and rearrange.
:::

::::aocm_block "Proposition" "6.16" "Passive cyclic work bound" "paper-6-16"
Let $`\mathscr E=(S,D,\Gamma)` be an evolution model,
$`H\in C^1(D,\mathbb R)`, and
$`P_{\mathrm{in}},P_{\mathrm{out}},\delta\in C^0(D,\mathbb R)` satisfy


$$`\Gamma H=P_{\mathrm{in}}-P_{\mathrm{out}}-\delta,
\qquad \delta\geq0.`


For every nonempty open interval $`I\subseteq\mathbb R`,
$`\eta\in\operatorname{Mot}_{\mathscr E}(I)`, and
$`a,b\in I` with $`a<b`,


$$`H(\eta(a))=H(\eta(b))
\quad\Longrightarrow\quad
\mathcal W_{P_{\mathrm{out}}}[\eta;a,b]
 \leq\mathcal W_{P_{\mathrm{in}}}[\eta;a,b].`



:::aocm_links
[Paper, p. 39](/../output/pdf/aocm.pdf#page=39) · {bpref "lean:AOCM.EvolutionModel.work_le_input_of_energy_eq"}[`EvolutionModel.work_le_input_of_energy_eq`]
:::
::::

:::aocm_proof
Apply Theorem [6.15](/chapter-6/#paper-6-15) and
$`\int_a^b\delta(\eta(t))\,dt\geq0`.
:::

:::aocm_block "Remark" "" "" ""
Input and output are signed power contributions to the displayed balance.
The cycle condition restores the specified stored energy; return of position
alone need not restore kinetic energy. Omitting a drive, a varying potential,
or another energy store may invalidate the balance. The bound requires
neither an energy lower bound nor motion for all time, and is not a
thermodynamic second-law statement.
:::

::::aocm_block "Proposition" "6.17" "Mechanical work balance" "paper-6-17"
Let $`\mathcal M_F=(Q,D,g,\nabla,F)` be a Newtonian model with
$`\nabla g=0`, and let $`(U,F_{\mathrm r})` be a potential
decomposition of $`F` on an open $`B\subseteq\mathbb R\times Q`.
Let $`E:D\to\mathbb R` be its mechanical energy and
$`F_{\mathrm{in}},F_{\mathrm{out}},F_{\mathrm d}
\in\operatorname{Force}^1(D)` satisfy


$$`F_{\mathrm r}=F_{\mathrm{in}}-F_{\mathrm{out}}+F_{\mathrm d}.`


For $`z=(t,(q,v_q))\in D`, put


$$`\begin{aligned}
P_{\mathrm{in}}(z)&:=F_{\mathrm{in}}(z)[v_q],&
P_{\mathrm{out}}(z)&:=F_{\mathrm{out}}(z)[v_q],\\
P_U(z)&:=\partial_tU((t,q)),&
\delta(z)&:=-F_{\mathrm d}(z)[v_q].
\end{aligned}`


For every nonempty open interval $`I\subseteq\mathbb R`,
$`\gamma\in\operatorname{Mot}_{\mathcal M_F}(I)`, and
$`a,b\in I` with $`a<b`,


$$`\begin{aligned}
\mathcal W_{P_{\mathrm{out}}}[\ell_\gamma;a,b]
={}&\mathcal W_{P_{\mathrm{in}}}[\ell_\gamma;a,b]
   +\mathcal W_{P_U}[\ell_\gamma;a,b]\\
 &+E(\ell_\gamma(a))-E(\ell_\gamma(b))
   -\mathcal W_\delta[\ell_\gamma;a,b].
\end{aligned}`



:::aocm_links
[Paper, p. 39](/../output/pdf/aocm.pdf#page=39) · {bpref "lean:AOCM.PotentialDecompositionOn.work_balance"}[`PotentialDecompositionOn.work_balance`] · {bpref "lean:AOCM.DomainPotential.timeDerivative_contMDiff"}[`DomainPotential.timeDerivative_contMDiff`]
:::
::::

:::aocm_proof
The potential and force regularity make the four power functions continuous.
Proposition [6.10](/chapter-6/#paper-6-10) and the force decomposition give
$`\Gamma_{g,\nabla,F}E=P_U+P_{\mathrm{in}}-P_{\mathrm{out}}-\delta`.
Proposition [4.18](/chapter-4/#paper-4-18) makes
$`\ell_\gamma` an evolution motion. Apply
Theorem [6.15](/chapter-6/#paper-6-15) and linearity of the integral.
:::

:::aocm_block "Remark" "" "" ""
The actual output force is $`-F_{\mathrm{out}}`. Thus positive
$`P_{\mathrm{out}}` removes energy from the modeled system.
If $`F_{\mathrm d}(z)[v_q]\leq0`, the preceding proposition supplies
the passive bound with total input power $`P_U+P_{\mathrm{in}}`.
The term $`P_U` accounts for the explicit time variation of the chosen potential.
:::
