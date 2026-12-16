import Rule30.MarchVault

namespace Rule30.MovingReel.March.Vault
open Center.Reverse (word)
open ForwardLoom.Braid (view)
open Drive (Command Good Program West boot rest)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 3000000

private theorem gate0 : ∀x y, Good (gate 0) (record x y) (stored (eval 0 x y)) := by
  decide +kernel

private theorem gate1 : ∀x y, Good (gate 1) (record x y) (stored (eval 1 x y)) := by
  decide +kernel

private theorem gate2 : ∀x y, Good (gate 2) (record x y) (stored (eval 2 x y)) := by
  decide +kernel

private theorem gate3 : ∀x y, Good (gate 3) (record x y) (stored (eval 3 x y)) := by
  decide +kernel

private theorem gate4 : ∀x y, Good (gate 4) (record x y) (stored (eval 4 x y)) := by
  decide +kernel

private theorem gate5 : ∀x y, Good (gate 5) (record x y) (stored (eval 5 x y)) := by
  decide +kernel

private theorem gate6 : ∀x y, Good (gate 6) (record x y) (stored (eval 6 x y)) := by
  decide +kernel

private theorem gate7 : ∀x y, Good (gate 7) (record x y) (stored (eval 7 x y)) := by
  decide +kernel

private theorem gate8 : ∀x y, Good (gate 8) (record x y) (stored (eval 8 x y)) := by
  decide +kernel

private theorem gate9 : ∀x y, Good (gate 9) (record x y) (stored (eval 9 x y)) := by
  decide +kernel

private theorem gate10 : ∀x y, Good (gate 10) (record x y) (stored (eval 10 x y)) := by
  decide +kernel

private theorem gate11 : ∀x y, Good (gate 11) (record x y) (stored (eval 11 x y)) := by
  decide +kernel

private theorem gate12 : ∀x y, Good (gate 12) (record x y) (stored (eval 12 x y)) := by
  decide +kernel

private theorem gate13 : ∀x y, Good (gate 13) (record x y) (stored (eval 13 x y)) := by
  decide +kernel

private theorem gate14 : ∀x y, Good (gate 14) (record x y) (stored (eval 14 x y)) := by
  decide +kernel

private theorem gate15 : ∀x y, Good (gate 15) (record x y) (stored (eval 15 x y)) := by
  decide +kernel

theorem table : ∀f x y, Good (gate f) (record x y) (stored (eval f x y)) := by
  intro f
  have e : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 ∨ f=5 ∨ f=6 ∨ f=7 ∨ f=8 ∨ f=9 ∨ f=10 ∨ f=11 ∨ f=12 ∨ f=13 ∨ f=14 ∨ f=15 := by
    revert f
    decide +kernel
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gate0
  · exact gate1
  · exact gate2
  · exact gate3
  · exact gate4
  · exact gate5
  · exact gate6
  · exact gate7
  · exact gate8
  · exact gate9
  · exact gate10
  · exact gate11
  · exact gate12
  · exact gate13
  · exact gate14
  · exact gate15

end Rule30.MovingReel.March.Vault
