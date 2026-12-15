import Rule30.HiddenTileTwigCheck

/-! The guard leaves nine common low cells on tick 7376.
The next 22 suffice for two shielded packet turns. -/
namespace Rule30.HiddenTile.Twig
open Two.Feedback
open Two.Feedback.Control.Dense (Steps safe)
open Willow (Slot pair)
open Mast (checked)

def commands := [195167,496229]
def plans : Steps := [(15,"1111111111111"),(8,"1111111111111")]
def accepts (i : Slot) (k : Nat) : Bool :=
  k != 0 && ((k-1)%512==190) &&
    Five.check (last i) commands plans 22 (((k-1)>>>9)%2^22)

def Strike (d j : Nat) := d=0 ∧ j=697 ∨ d=98 ∧ j=790
def swapped (r : Bool) (d j : Nat) : Bool :=
  let z := checked 0 (seed (pair true r)) d
  z != 0 && accepts (pair false r) (checked d ((z-1) ^^^ 2^j) (7376-d))

set_option exponentiation.threshold 16000
set_option maxHeartbeats 40000000
set_option maxRecDepth 40000

theorem commands.safe : commands.all safe=true := by decide +kernel

private theorem a0 : accepts 0 (checked 0 (seed 0) 7376)=true := by decide +kernel
private theorem a1 : accepts 1 (checked 0 (seed 1) 7376)=true := by decide +kernel
private theorem a2 : accepts 2 (checked 0 (seed 2) 7376)=true := by decide +kernel
private theorem a3 : accepts 3 (checked 0 (seed 3) 7376)=true := by decide +kernel
private theorem b0 : swapped false 0 697=true := by decide +kernel
private theorem b1 : swapped true 0 697=true := by decide +kernel
private theorem c0 : swapped false 98 790=true := by decide +kernel
private theorem c1 : swapped true 98 790=true := by decide +kernel

theorem ordinary (i : Slot) : accepts i (checked 0 (seed i) 7376)=true := by
  have a : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide +revert
  rcases a with rfl|rfl|rfl|rfl
  · exact a0
  · exact a1
  · exact a2
  exact a3

theorem edited (r : Bool) {d j : Nat} (h : Strike d j) : swapped r d j=true := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · cases r
    · exact b0
    exact b1
  cases r
  · exact c0
  exact c1

end Rule30.HiddenTile.Twig
