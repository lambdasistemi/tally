import Lake
open Lake DSL

package tally where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib Tally where
  roots := #[`Tally.Channel, `Tally.ChannelGoals, `Tally.ChannelInversions]
