import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#aocm_dependency_labels

#doc (Manual) "8. Identification in Particle Systems" =>
%%%
tag := "formal-8"
number := false
%%%

:::group "section-8"
Identification in Particle Systems
:::

:::definition "lean:AOCM.Particles.balanceOperator" (lean := "AOCM.Particles.balanceOperator") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.balanceOperator`

Paper: [Definition 8.1 (Balance operator of a particle history)](/chapter-8/#paper-8-1).
:::

:::theorem "lean:AOCM.Particles.positive_balance_kernel_iff" (lean := "AOCM.Particles.positive_balance_kernel_iff") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.positive_balance_kernel_iff`

Paper: [Proposition 8.2 (Mass-ratio identification: balance-kernel criterion)](/chapter-8/#paper-8-2).
:::

:::theorem "lean:AOCM.Particles.balance_kernel_rank_iff" (lean := "AOCM.Particles.balance_kernel_rank_iff") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.balance_kernel_rank_iff`

Paper: [Proposition 8.2 (Mass-ratio identification: balance-kernel criterion)](/chapter-8/#paper-8-2).
:::

:::theorem "lean:AOCM.Particles.Examples.two_particle_mass_ratio" (lean := "AOCM.Particles.Examples.two_particle_mass_ratio") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.Examples.two_particle_mass_ratio`

Paper: [Example (A two-particle history determines a mass ratio)](/chapter-8/#paper-8-ex1).
:::

:::theorem "lean:AOCM.Particles.Examples.third_mass_free" (lean := "AOCM.Particles.Examples.third_mass_free") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.Examples.third_mass_free`

Paper: [Example (An unaccelerated particle leaves a mass ratio free)](/chapter-8/#paper-8-ex2).
:::

:::definition "lean:AOCM.Particles.Spring.domain" (lean := "AOCM.Particles.Spring.domain") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.Spring.domain`

Paper: [Definition 8.3 (Hooke's law: two-particle spring model)](/chapter-8/#paper-8-3).
:::

:::definition "lean:AOCM.Particles.Spring.mechanicalModel" (lean := "AOCM.Particles.Spring.mechanicalModel") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.Spring.mechanicalModel`

Paper: [Definition 8.3 (Hooke's law: two-particle spring model)](/chapter-8/#paper-8-3).
:::

:::theorem "lean:AOCM.Particles.Spring.ordered_open" (lean := "AOCM.Particles.Spring.ordered_open") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.Spring.ordered_open`

Paper: [Definition 8.3 (Hooke's law: two-particle spring model)](/chapter-8/#paper-8-3).
:::

:::theorem "lean:AOCM.Particles.Spring.forceValue_regular" (lean := "AOCM.Particles.Spring.forceValue_regular") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.Spring.forceValue_regular`

Paper: [Definition 8.3 (Hooke's law: two-particle spring model)](/chapter-8/#paper-8-3).
:::

:::theorem "lean:AOCM.Particles.Spring.potential_identity" (lean := "AOCM.Particles.Spring.potential_identity") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.Spring.potential_identity`

Paper: [Proposition 8.4 (Mechanical-energy conservation (two-particle spring))](/chapter-8/#paper-8-4).
:::

:::theorem "lean:AOCM.Particles.Spring.energy_conserved" (lean := "AOCM.Particles.Spring.energy_conserved") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.Spring.energy_conserved`

Paper: [Proposition 8.4 (Mechanical-energy conservation (two-particle spring))](/chapter-8/#paper-8-4).
:::

:::theorem "lean:AOCM.Particles.Spring.full_history_identification" (lean := "AOCM.Particles.Spring.full_history_identification") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.Spring.full_history_identification`

Paper: [Proposition 8.5 (Spring-parameter identification (particle histories))](/chapter-8/#paper-8-5).
:::

:::theorem "lean:AOCM.Particles.Spring.unextended_history" (lean := "AOCM.Particles.Spring.unextended_history") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.Spring.unextended_history`

Paper: [Example (An unextended spring gives no mass information)](/chapter-8/#paper-8-ex3).
:::

:::theorem "lean:AOCM.Particles.Spring.separation_identification" (lean := "AOCM.Particles.Spring.separation_identification") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.Spring.separation_identification`

Paper: [Proposition 8.6 (Mass identification (separation history))](/chapter-8/#paper-8-6).
:::

:::definition "lean:AOCM.Particles.equilibriumLinear" (lean := "AOCM.Particles.equilibriumLinear") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.equilibriumLinear`

Paper: [Definition 8.7 (Equilibrium operator (central pair forces))](/chapter-8/#paper-8-7).
:::

:::definition "lean:AOCM.Particles.equilibriumOperator" (lean := "AOCM.Particles.equilibriumOperator") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.equilibriumOperator`

Paper: [Definition 8.7 (Equilibrium operator (central pair forces))](/chapter-8/#paper-8-7).
:::

:::theorem "lean:AOCM.Particles.pointwise_pair_existence" (lean := "AOCM.Particles.pointwise_pair_existence") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.pointwise_pair_existence`

Paper: [Proposition 8.8 (Pair-force solvability (pointwise))](/chapter-8/#paper-8-8).
:::

:::theorem "lean:AOCM.Particles.pointwise_pair_range" (lean := "AOCM.Particles.pointwise_pair_range") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.pointwise_pair_range`

Paper: [Proposition 8.8 (Pair-force solvability (pointwise))](/chapter-8/#paper-8-8).
:::

:::theorem "lean:AOCM.Particles.pointwise_pair_fiber" (lean := "AOCM.Particles.pointwise_pair_fiber") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.pointwise_pair_fiber`

Paper: [Proposition 8.9 (Pair-force solution family (pointwise))](/chapter-8/#paper-8-9).
:::

:::theorem "lean:AOCM.Particles.pointwise_pair_unique" (lean := "AOCM.Particles.pointwise_pair_unique") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.pointwise_pair_unique`

Paper: [Proposition 8.10 (Pair-force uniqueness (pointwise))](/chapter-8/#paper-8-10).
:::

:::theorem "lean:AOCM.Particles.Examples.balanced_not_realizable" (lean := "AOCM.Particles.Examples.balanced_not_realizable") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.Examples.balanced_not_realizable`

Paper: [Example (Balanced resultants without a central pair realization)](/chapter-8/#paper-8-ex4).
:::

:::definition "lean:AOCM.Particles.PairProblem" (lean := "AOCM.Particles.PairProblem") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.PairProblem`

Paper: [Definition 8.11 (Central pair-force realization)](/chapter-8/#paper-8-11).
:::

:::definition "lean:AOCM.Particles.PairProblem.IsRealization" (lean := "AOCM.Particles.PairProblem.IsRealization") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.PairProblem.IsRealization`

Paper: [Definition 8.11 (Central pair-force realization)](/chapter-8/#paper-8-11).
:::

:::theorem "lean:AOCM.Particles.PairProblem.coefficient_correspondence" (lean := "AOCM.Particles.PairProblem.coefficient_correspondence") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.PairProblem.coefficient_correspondence`

Paper: [Proposition 8.12 (Central pair-force correspondence)](/chapter-8/#paper-8-12).
:::

:::theorem "lean:AOCM.Particles.PairProblem.regular_pair_identification" (lean := "AOCM.Particles.PairProblem.regular_pair_identification") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.PairProblem.regular_pair_identification`

Paper: [Proposition 8.13 (Pair-force identification (regular laws))](/chapter-8/#paper-8-13).
:::

:::theorem "lean:AOCM.Particles.PairProblem.regular_pair_formula" (lean := "AOCM.Particles.PairProblem.regular_pair_formula") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.PairProblem.regular_pair_formula`

Paper: [Proposition 8.13 (Pair-force identification (regular laws))](/chapter-8/#paper-8-13).
:::

:::theorem "lean:AOCM.Particles.Examples.invisible_pair_forces" (lean := "AOCM.Particles.Examples.invisible_pair_forces") (autoDeps := true) (parent := "section-8")
`AOCM.Particles.Examples.invisible_pair_forces`

Paper: [Example (Identical dynamics with different pair forces)](/chapter-8/#paper-8-ex5).
:::
