import AOCMVerso.Support
import AOCMVerso.Registry

open Verso.Genre Verso.Genre.Manual Informal AOCMVerso

set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.foldProofBlocks true

#aocm_dependency_labels

#doc (Manual) "6. Energy" =>
%%%
tag := "formal-6"
number := false
%%%

:::group "section-6"
Energy
:::

:::definition "lean:AOCM.EvolutionField.IsFirstIntegral" (lean := "AOCM.EvolutionField.IsFirstIntegral") (autoDeps := true) (parent := "section-6")
`AOCM.EvolutionField.IsFirstIntegral`

Paper: [Definition 6.1 (First integral)](/chapter-6/#paper-6-1).
:::

:::definition "lean:AOCM.EvolutionField.observableRate" (lean := "AOCM.EvolutionField.observableRate") (autoDeps := true) (parent := "section-6")
`AOCM.EvolutionField.observableRate`

Paper: [Definition 6.1 (First integral)](/chapter-6/#paper-6-1).
:::

:::definition "lean:AOCM.EvolutionModel.IsFirstIntegral" (lean := "AOCM.EvolutionModel.IsFirstIntegral") (autoDeps := true) (parent := "section-6")
`AOCM.EvolutionModel.IsFirstIntegral`

Paper: [Definition 6.1 (First integral)](/chapter-6/#paper-6-1).
:::

:::definition "lean:AOCM.EvolutionModel.observableRate" (lean := "AOCM.EvolutionModel.observableRate") (autoDeps := true) (parent := "section-6")
`AOCM.EvolutionModel.observableRate`

Paper: [Definition 6.1 (First integral)](/chapter-6/#paper-6-1).
:::

:::theorem "lean:AOCM.EvolutionModel.firstIntegral_iff_constant_on_motions" (lean := "AOCM.EvolutionModel.firstIntegral_iff_constant_on_motions") (autoDeps := true) (parent := "section-6")
`AOCM.EvolutionModel.firstIntegral_iff_constant_on_motions`

Paper: [Proposition 6.2 (Characterization of first integrals)](/chapter-6/#paper-6-2).
:::

:::theorem "lean:AOCM.EvolutionModel.observableRate_on_motion" (lean := "AOCM.EvolutionModel.observableRate_on_motion") (autoDeps := true) (parent := "section-6")
`AOCM.EvolutionModel.observableRate_on_motion`

Paper: [Proposition 6.2 (Characterization of first integrals)](/chapter-6/#paper-6-2).
:::

:::theorem "lean:AOCM.TimeInterval.scalarDeriv_zero_iff_constant" (lean := "AOCM.TimeInterval.scalarDeriv_zero_iff_constant") (autoDeps := true) (parent := "section-6")
`AOCM.TimeInterval.scalarDeriv_zero_iff_constant`

Paper: [Proposition 6.2 (Characterization of first integrals)](/chapter-6/#paper-6-2).
:::

:::theorem "lean:AOCM.EvolutionModel.firstIntegral_constant_on_motion" (lean := "AOCM.EvolutionModel.firstIntegral_constant_on_motion") (autoDeps := true) (parent := "section-6")
`AOCM.EvolutionModel.firstIntegral_constant_on_motion`

Paper: [Proposition 6.2 (Characterization of first integrals)](/chapter-6/#paper-6-2).
:::

:::theorem "lean:AOCM.EvolutionModel.dissipation_zero_on_Icc_of_energy_eq" (lean := "AOCM.EvolutionModel.dissipation_zero_on_Icc_of_energy_eq") (autoDeps := true) (parent := "section-6")
`AOCM.EvolutionModel.dissipation_zero_on_Icc_of_energy_eq`

Paper: [Proposition 6.3 (Dissipation: energy-return obstruction)](/chapter-6/#paper-6-3).
:::

:::definition "lean:AOCM.ReferenceConnection.IsMetricCompatible" (lean := "AOCM.ReferenceConnection.IsMetricCompatible") (autoDeps := true) (parent := "section-6")
`AOCM.ReferenceConnection.IsMetricCompatible`

Paper: [Definition 6.4 (Metric compatibility)](/chapter-6/#paper-6-4).
:::

:::definition "lean:AOCM.MassMetric.kineticEnergy" (lean := "AOCM.MassMetric.kineticEnergy") (autoDeps := true) (parent := "section-6")
`AOCM.MassMetric.kineticEnergy`

Paper: [Definition 6.5 (Kinetic energy)](/chapter-6/#paper-6-5).
:::

:::theorem "lean:AOCM.MassMetric.kineticEnergy_smooth" (lean := "AOCM.MassMetric.kineticEnergy_smooth") (autoDeps := true) (parent := "section-6")
`AOCM.MassMetric.kineticEnergy_smooth`

Paper: [Definition 6.5 (Kinetic energy)](/chapter-6/#paper-6-5).
:::

:::theorem "lean:AOCM.MassMetric.kineticEnergy_nonnegative" (lean := "AOCM.MassMetric.kineticEnergy_nonnegative") (autoDeps := true) (parent := "section-6")
`AOCM.MassMetric.kineticEnergy_nonnegative`

Paper: [Definition 6.5 (Kinetic energy)](/chapter-6/#paper-6-5).
:::

:::theorem "lean:AOCM.MassMetric.kineticEnergy_eq_zero_iff" (lean := "AOCM.MassMetric.kineticEnergy_eq_zero_iff") (autoDeps := true) (parent := "section-6")
`AOCM.MassMetric.kineticEnergy_eq_zero_iff`

Paper: [Definition 6.5 (Kinetic energy)](/chapter-6/#paper-6-5).
:::

:::definition "lean:AOCM.GeneralizedForceLaw.power" (lean := "AOCM.GeneralizedForceLaw.power") (autoDeps := true) (parent := "section-6")
`AOCM.GeneralizedForceLaw.power`

Paper: [Definition 6.6 (Power)](/chapter-6/#paper-6-6).
:::

:::theorem "lean:AOCM.GeneralizedForceLaw.power_contMDiff" (lean := "AOCM.GeneralizedForceLaw.power_contMDiff") (autoDeps := true) (parent := "section-6")
`AOCM.GeneralizedForceLaw.power_contMDiff`

Paper: [Definition 6.6 (Power)](/chapter-6/#paper-6-6).
:::

:::theorem "lean:AOCM.GeneralizedForceLaw.power_alongHistory" (lean := "AOCM.GeneralizedForceLaw.power_alongHistory") (autoDeps := true) (parent := "section-6")
`AOCM.GeneralizedForceLaw.power_alongHistory`

Paper: [Definition 6.6 (Power)](/chapter-6/#paper-6-6).
:::

:::theorem "lean:AOCM.MassMetric.work_energy" (lean := "AOCM.MassMetric.work_energy") (autoDeps := true) (parent := "section-6")
`AOCM.MassMetric.work_energy`

Paper: [Theorem 6.7 (Work–energy theorem (differential form))](/chapter-6/#paper-6-7).
:::

:::theorem "lean:AOCM.MassMetric.work_energy_on_motion" (lean := "AOCM.MassMetric.work_energy_on_motion") (autoDeps := true) (parent := "section-6")
`AOCM.MassMetric.work_energy_on_motion`

Paper: [Theorem 6.7 (Work–energy theorem (differential form))](/chapter-6/#paper-6-7).
:::

:::definition "lean:AOCM.PotentialDomain" (lean := "AOCM.PotentialDomain") (autoDeps := true) (parent := "section-6")
`AOCM.PotentialDomain`

Paper: [Definition 6.8 (Potential decomposition)](/chapter-6/#paper-6-8).
:::

:::definition "lean:AOCM.PotentialDomain.Covers" (lean := "AOCM.PotentialDomain.Covers") (autoDeps := true) (parent := "section-6")
`AOCM.PotentialDomain.Covers`

Paper: [Definition 6.8 (Potential decomposition)](/chapter-6/#paper-6-8).
:::

:::definition "lean:AOCM.PotentialOn" (lean := "AOCM.PotentialOn") (autoDeps := true) (parent := "section-6")
`AOCM.PotentialOn`

Paper: [Definition 6.8 (Potential decomposition)](/chapter-6/#paper-6-8).
:::

:::definition "lean:AOCM.PotentialDecompositionOn" (lean := "AOCM.PotentialDecompositionOn") (autoDeps := true) (parent := "section-6")
`AOCM.PotentialDecompositionOn`

Paper: [Definition 6.8 (Potential decomposition)](/chapter-6/#paper-6-8).
:::

:::definition "lean:AOCM.DomainPotential.timeDerivative" (lean := "AOCM.DomainPotential.timeDerivative") (autoDeps := true) (parent := "section-6")
`AOCM.DomainPotential.timeDerivative`

Paper: [Definition 6.8 (Potential decomposition)](/chapter-6/#paper-6-8).
:::

:::definition "lean:AOCM.DomainPotential.configurationDifferential" (lean := "AOCM.DomainPotential.configurationDifferential") (autoDeps := true) (parent := "section-6")
`AOCM.DomainPotential.configurationDifferential`

Paper: [Definition 6.8 (Potential decomposition)](/chapter-6/#paper-6-8).
:::

:::theorem "lean:AOCM.DomainPotential.rate_onStates" (lean := "AOCM.DomainPotential.rate_onStates") (autoDeps := true) (parent := "section-6")
`AOCM.DomainPotential.rate_onStates`

Paper: [Definition 6.8 (Potential decomposition)](/chapter-6/#paper-6-8).
:::

:::definition "lean:AOCM.PotentialDecompositionOn.mechanicalEnergy" (lean := "AOCM.PotentialDecompositionOn.mechanicalEnergy") (autoDeps := true) (parent := "section-6")
`AOCM.PotentialDecompositionOn.mechanicalEnergy`

Paper: [Definition 6.9 (Mechanical energy)](/chapter-6/#paper-6-9).
:::

:::theorem "lean:AOCM.PotentialDecompositionOn.mechanicalEnergy_contMDiff" (lean := "AOCM.PotentialDecompositionOn.mechanicalEnergy_contMDiff") (autoDeps := true) (parent := "section-6")
`AOCM.PotentialDecompositionOn.mechanicalEnergy_contMDiff`

Paper: [Definition 6.9 (Mechanical energy)](/chapter-6/#paper-6-9).
:::

:::theorem "lean:AOCM.PotentialDecompositionOn.mechanicalEnergy_balance" (lean := "AOCM.PotentialDecompositionOn.mechanicalEnergy_balance") (autoDeps := true) (parent := "section-6")
`AOCM.PotentialDecompositionOn.mechanicalEnergy_balance`

Paper: [Proposition 6.10 (Mechanical-energy balance)](/chapter-6/#paper-6-10).
:::

:::theorem "lean:AOCM.PotentialDecompositionOn.mechanicalEnergy_conserved" (lean := "AOCM.PotentialDecompositionOn.mechanicalEnergy_conserved") (autoDeps := true) (parent := "section-6")
`AOCM.PotentialDecompositionOn.mechanicalEnergy_conserved`

Paper: [Theorem 6.11 (Conservation of mechanical energy)](/chapter-6/#paper-6-11).
:::

:::theorem "lean:AOCM.SecondOrderField.configuration_constant_on_Icc_of_energy_eq" (lean := "AOCM.SecondOrderField.configuration_constant_on_Icc_of_energy_eq") (autoDeps := true) (parent := "section-6")
`AOCM.SecondOrderField.configuration_constant_on_Icc_of_energy_eq`

Paper: [Theorem 6.12 (Strict dissipation: energy-return obstruction)](/chapter-6/#paper-6-12).
:::

:::theorem "lean:AOCM.SecondOrderField.configuration_constant_of_periodic_state_of_factorization" (lean := "AOCM.SecondOrderField.configuration_constant_of_periodic_state_of_factorization") (autoDeps := true) (parent := "section-6")
`AOCM.SecondOrderField.configuration_constant_of_periodic_state_of_factorization`

Paper: [Theorem 6.13 (No nonconstant periodic motion under strict dissipation)](/chapter-6/#paper-6-13).
:::

:::definition "lean:AOCM.EvolutionModel.work" (lean := "AOCM.EvolutionModel.work") (autoDeps := true) (parent := "section-6")
`AOCM.EvolutionModel.work`

Paper: [Definition 6.14 (Work of a power observable)](/chapter-6/#paper-6-14).
:::

:::theorem "lean:AOCM.EvolutionModel.work_balance" (lean := "AOCM.EvolutionModel.work_balance") (autoDeps := true) (parent := "section-6")
`AOCM.EvolutionModel.work_balance`

Paper: [Theorem 6.15 (Work–energy balance (integral form))](/chapter-6/#paper-6-15).
:::

:::theorem "lean:AOCM.EvolutionModel.work_le_input_of_energy_eq" (lean := "AOCM.EvolutionModel.work_le_input_of_energy_eq") (autoDeps := true) (parent := "section-6")
`AOCM.EvolutionModel.work_le_input_of_energy_eq`

Paper: [Proposition 6.16 (Passive cyclic work bound)](/chapter-6/#paper-6-16).
:::

:::theorem "lean:AOCM.PotentialDecompositionOn.work_balance" (lean := "AOCM.PotentialDecompositionOn.work_balance") (autoDeps := true) (parent := "section-6")
`AOCM.PotentialDecompositionOn.work_balance`

Paper: [Proposition 6.17 (Mechanical work balance)](/chapter-6/#paper-6-17).
:::

:::theorem "lean:AOCM.DomainPotential.timeDerivative_contMDiff" (lean := "AOCM.DomainPotential.timeDerivative_contMDiff") (autoDeps := true) (parent := "section-6")
`AOCM.DomainPotential.timeDerivative_contMDiff`

Paper: [Proposition 6.17 (Mechanical work balance)](/chapter-6/#paper-6-17).
:::
