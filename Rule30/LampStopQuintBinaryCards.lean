import Rule30.LampStopQuintBinaryCode
import Rule30.LampStopQuintCards

/-!
Seven cards select one of two permutations. Word number k is the
interface with k cards still to run. At one remaining card the
ordinary Quint state is already present. The last card restores the
binary input interface. Six subsequent transitions share their
complete west across all ten incoming cases.
-/
namespace Rule30.LampStop.Quint.Binary
open Borrow.Toggle (Word)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 140000000

def head : State → Word :=
  pick ⟨0x16ff,0x3ec03⟩ ⟨0x0cff,0xcee03⟩ ⟨0x23ff,0xbb803⟩ ⟨0x1bff,0x33003⟩ ⟨0x38ff,0xc3e03⟩

def word : Nat → Bool → State → Word
  | 0, d => head ∘ advance d
  | 1, d => initial ∘ advance d
  | 2, false => pick ⟨0x3739,0xe3ecf⟩ ⟨0x0c39,0x0cecf⟩ ⟨0x2339,0xbbecf⟩ ⟨0x0e39,0xfeecf⟩ ⟨0x2b39,0x33ecf⟩
  | 2, true => pick ⟨0x0c39,0x0cecf⟩ ⟨0x2b39,0x33ecf⟩ ⟨0x3739,0xe3ecf⟩ ⟨0x0e39,0xfeecf⟩ ⟨0x2339,0xbbecf⟩
  | 3, false => pick ⟨0x27f0,0xc3330⟩ ⟨0x0df0,0xefb30⟩ ⟨0x3bb0,0xfb330⟩ ⟨0x0fb0,0x3e330⟩ ⟨0x37f0,0x33330⟩
  | 3, true => pick ⟨0x0df0,0xefb30⟩ ⟨0x37f0,0x33330⟩ ⟨0x27f0,0xc3330⟩ ⟨0x0fb0,0x3e330⟩ ⟨0x3bb0,0xfb330⟩
  | 4, false => pick ⟨0x1f14,0xee0cc⟩ ⟨0x2d14,0xf80cc⟩ ⟨0x0694,0x3eccc⟩ ⟨0x1694,0xeeccc⟩ ⟨0x1514,0xb00cc⟩
  | 4, true => pick ⟨0x2d14,0xf80cc⟩ ⟨0x1514,0xb00cc⟩ ⟨0x1f14,0xee0cc⟩ ⟨0x3094,0xeeccc⟩ ⟨0x0694,0x3eccc⟩
  | 5, false => pick ⟨0x291f,0x3bec3⟩ ⟨0x3a1f,0xb0ec3⟩ ⟨0x2c9f,0xfecc3⟩ ⟨0x189f,0xeecc3⟩ ⟨0x1d1f,0xe3ec3⟩
  | 5, true => pick ⟨0x3a1f,0xb0ec3⟩ ⟨0x1d1f,0xe3ec3⟩ ⟨0x191f,0x3bec3⟩ ⟨0x3b9f,0xf8cc3⟩ ⟨0x2c9f,0xfecc3⟩
  | 6, false => pick ⟨0x2bf2,0xccf8e⟩ ⟨0x1272,0x33b8e⟩ ⟨0x16f2,0x33f8e⟩ ⟨0x26f2,0xe3f8e⟩ ⟨0x3172,0xf8f8e⟩
  | 6, true => pick ⟨0x0a72,0x33b8e⟩ ⟨0x37f2,0xb8f8e⟩ ⟨0x2372,0x0cf8e⟩ ⟨0x13f2,0xeef8e⟩ ⟨0x16f2,0x33f8e⟩
  | _, _ => head

theorem verified (n : Nat) (e : 0<n) (l : n≤7) (d : Bool) (s : State) :
    Good (word n d s) := by
  apply Verify.valid
  rcases show n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases d <;> revert s <;> decide +kernel

theorem next (n : Nat) (l : n<6) (d : Bool) (s : State) :
    Link (word (n+1) false 0) (word (n+1) d s) (word n false 0) (word n d s) := by
  apply Bridge.link
  rcases show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl <;> cases d <;> revert s <;> decide +kernel

theorem first (d : Bool) (s : State) :
    Link (head 0) (head s) (word 6 d 0) (word 6 d s) := by
  apply Bridge.link
  cases d <;> revert s <;> decide +kernel

end Rule30.LampStop.Quint.Binary
