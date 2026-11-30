import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#aocm_dependency_labels

#doc (Manual) "7. Newtonian Particle Systems" =>
%%%
tag := "formal-7"
number := false
%%%

:::group "section-7"
Newtonian Particle Systems
:::

:::definition "lean:AOCM.Particles.Model" (lean := "AOCM.Particles.Model") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Model`

Paper: [Definition 7.1 (Newtonian particle model)](/chapter-7/#paper-7-1).
:::

:::definition "lean:AOCM.Particles.Model.toNewtonianModel" (lean := "AOCM.Particles.Model.toNewtonianModel") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Model.toNewtonianModel`

Paper: [Definition 7.1 (Newtonian particle model)](/chapter-7/#paper-7-1).
:::

:::definition "lean:AOCM.Particles.Model.toEvolutionModel" (lean := "AOCM.Particles.Model.toEvolutionModel") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Model.toEvolutionModel`

Paper: [Definition 7.1 (Newtonian particle model)](/chapter-7/#paper-7-1).
:::

:::definition "lean:AOCM.Particles.Model.Motion" (lean := "AOCM.Particles.Model.Motion") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Model.Motion`

Paper: [Definition 7.1 (Newtonian particle model)](/chapter-7/#paper-7-1).
:::

:::theorem "lean:AOCM.Particles.Model.newton_second_law" (lean := "AOCM.Particles.Model.newton_second_law") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Model.newton_second_law`

Paper: [Proposition 7.2 (Newton's second law (constant-mass form))](/chapter-7/#paper-7-2).
:::

:::theorem "lean:AOCM.Particles.Model.realizesModel" (lean := "AOCM.Particles.Model.realizesModel") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Model.realizesModel`

Paper: [Proposition 7.2 (Newton's second law (constant-mass form))](/chapter-7/#paper-7-2).
:::

:::definition "lean:AOCM.Particles.Interaction" (lean := "AOCM.Particles.Interaction") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Interaction`

Paper: [Definition 7.3 (Force decomposition: external and pair contributions)](/chapter-7/#paper-7-3).
:::

:::definition "lean:AOCM.Particles.Interaction.Reciprocal" (lean := "AOCM.Particles.Interaction.Reciprocal") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Interaction.Reciprocal`

Paper: [Definition 7.4 (Newton's third law (reciprocal form))](/chapter-7/#paper-7-4).
:::

:::definition "lean:AOCM.Particles.Interaction.Central" (lean := "AOCM.Particles.Interaction.Central") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Interaction.Central`

Paper: [Definition 7.5 (Central pair forces)](/chapter-7/#paper-7-5).
:::

:::definition "lean:AOCM.Particles.Model.linearMomentum" (lean := "AOCM.Particles.Model.linearMomentum") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Model.linearMomentum`

Paper: [Definition 7.6 (Total linear momentum)](/chapter-7/#paper-7-6).
:::

:::theorem "lean:AOCM.Particles.Model.linearMomentum_balance" (lean := "AOCM.Particles.Model.linearMomentum_balance") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Model.linearMomentum_balance`

Paper: [Theorem 7.7 (Linear-momentum balance)](/chapter-7/#paper-7-7).
:::

:::theorem "lean:AOCM.Particles.Model.linearMomentum_conserved" (lean := "AOCM.Particles.Model.linearMomentum_conserved") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Model.linearMomentum_conserved`

Paper: [Theorem 7.8 (Conservation of total linear momentum)](/chapter-7/#paper-7-8).
:::

:::definition "lean:AOCM.Particles.Model.centerOfMass" (lean := "AOCM.Particles.Model.centerOfMass") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Model.centerOfMass`

Paper: [Definition 7.9 (Center of mass)](/chapter-7/#paper-7-9).
:::

:::theorem "lean:AOCM.Particles.Model.totalMass_positive" (lean := "AOCM.Particles.Model.totalMass_positive") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Model.totalMass_positive`

Paper: [Definition 7.9 (Center of mass)](/chapter-7/#paper-7-9).
:::

:::theorem "lean:AOCM.Particles.Model.centerOfMass_balance" (lean := "AOCM.Particles.Model.centerOfMass_balance") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Model.centerOfMass_balance`

Paper: [Theorem 7.10 (Center-of-mass theorem)](/chapter-7/#paper-7-10).
:::

:::definition "lean:AOCM.Particles.Model.angularMomentum" (lean := "AOCM.Particles.Model.angularMomentum") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Model.angularMomentum`

Paper: [Definition 7.11 (Total angular momentum)](/chapter-7/#paper-7-11).
:::

:::theorem "lean:AOCM.Particles.Model.angularMomentum_balance" (lean := "AOCM.Particles.Model.angularMomentum_balance") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Model.angularMomentum_balance`

Paper: [Theorem 7.12 (Angular-momentum balance)](/chapter-7/#paper-7-12).
:::

:::theorem "lean:AOCM.Particles.Model.angularMomentum_conserved" (lean := "AOCM.Particles.Model.angularMomentum_conserved") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Model.angularMomentum_conserved`

Paper: [Theorem 7.13 (Conservation of total angular momentum)](/chapter-7/#paper-7-13).
:::

:::definition "lean:AOCM.Particles.angularMomentumAbout" (lean := "AOCM.Particles.angularMomentumAbout") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.angularMomentumAbout`

Paper: [Definition 7.14 (Angular momentum about a reference-point history)](/chapter-7/#paper-7-14).
:::

:::theorem "lean:AOCM.Particles.Model.angularMomentumAbout_balance" (lean := "AOCM.Particles.Model.angularMomentumAbout_balance") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Model.angularMomentumAbout_balance`

Paper: [Proposition 7.15 (Angular-momentum balance (moving reference point))](/chapter-7/#paper-7-15).
:::

:::theorem "lean:AOCM.Particles.Model.angularMomentumAbout_center_balance" (lean := "AOCM.Particles.Model.angularMomentumAbout_center_balance") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Model.angularMomentumAbout_center_balance`

Paper: [Proposition 7.16 (Angular-momentum balance about the center of mass)](/chapter-7/#paper-7-16).
:::

:::theorem "lean:AOCM.Particles.Examples.moving_origin" (lean := "AOCM.Particles.Examples.moving_origin") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Examples.moving_origin`

Paper: [Example (Angular momentum (moving reference point): zero torque without conservation)](/chapter-7/#paper-7-ex1).
:::

:::definition "lean:AOCM.Particles.Model.centerVelocity" (lean := "AOCM.Particles.Model.centerVelocity") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Model.centerVelocity`

Paper: [Definition 7.17 (Center-of-mass velocity)](/chapter-7/#paper-7-17).
:::

:::definition "lean:AOCM.Particles.Model.centerKineticEnergy" (lean := "AOCM.Particles.Model.centerKineticEnergy") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Model.centerKineticEnergy`

Paper: [Definition 7.18 (Center-of-mass kinetic energy)](/chapter-7/#paper-7-18).
:::

:::definition "lean:AOCM.Particles.Model.relativeKineticEnergy" (lean := "AOCM.Particles.Model.relativeKineticEnergy") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Model.relativeKineticEnergy`

Paper: [Definition 7.19 (Relative kinetic energy)](/chapter-7/#paper-7-19).
:::

:::theorem "lean:AOCM.Particles.Model.konig" (lean := "AOCM.Particles.Model.konig") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Model.konig`

Paper: [Theorem 7.20 (König's theorem)](/chapter-7/#paper-7-20).
:::

:::theorem "lean:AOCM.Particles.Model.centerKineticEnergy_balance" (lean := "AOCM.Particles.Model.centerKineticEnergy_balance") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Model.centerKineticEnergy_balance`

Paper: [Proposition 7.21 (Center-of-mass kinetic-energy balance)](/chapter-7/#paper-7-21).
:::

:::theorem "lean:AOCM.Particles.Model.relativeKineticEnergy_balance" (lean := "AOCM.Particles.Model.relativeKineticEnergy_balance") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Model.relativeKineticEnergy_balance`

Paper: [Proposition 7.22 (Relative kinetic-energy balance)](/chapter-7/#paper-7-22).
:::

:::theorem "lean:AOCM.Particles.Examples.internal_damping" (lean := "AOCM.Particles.Examples.internal_damping") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Examples.internal_damping`

Paper: [Example (Internal damping: momentum conservation with kinetic-energy loss)](/chapter-7/#paper-7-ex2).
:::

:::theorem "lean:AOCM.Particles.Model.centerOfMass_affine" (lean := "AOCM.Particles.Model.centerOfMass_affine") (autoDeps := true) (parent := "section-7")
`AOCM.Particles.Model.centerOfMass_affine`

Paper: [Theorem 7.23 (No internal propulsion: uniform center-of-mass motion)](/chapter-7/#paper-7-23).
:::
