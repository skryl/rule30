import Rule30.DoubleRelayBobbinScriptLatch
import Rule30.DoubleRelayBobbinScriptBoot

/-! The recurring signal also works with the logarithmic binary input loader and a fixed twelve-height reader. The cyclic-tag orbit remains live on both branches. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Latch
open Track (Kind Controller Ready kind count sweep entry)
open Weave.Counter (Safe Move)
open Deck (Cell Item)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

namespace Compact
open Boot (code label inverse initial)

def payload := Install.payload Boot.alphabet Boot.program
def source := Install.source Boot.alphabet Boot.program
def encoding := Install.encoding Boot.alphabet Boot.program
def depth := Install.depth Boot.alphabet Boot.program

theorem eight : source.size=8 := rfl
theorem rules : List.ofFn source.rules=Track.Shape.appendants payload := rfl
theorem blank : encoding.left.bits=[false] ∧ encoding.right.bits=[false] := ⟨rfl,rfl⟩

theorem height : Boot.alphabet.h=12 := by
  have h : Nat.log2 (3*1053+2)=11 := by
    have a : 11 ≤ Nat.log2 (3*1053+2) := (Nat.le_log2 (by decide)).mpr (by decide)
    have b : Nat.log2 (3*1053+2) < 12 := (Nat.log2_lt (by decide)).mpr (by decide)
    omega
  rw [Track.Alphabet.h,Boot.letters,h]

theorem payloadBound : payload.length≤64424902656 := by
  have h := Boot.alphabet.capacity_tight (controller Boot.program) (r:=2)
    (fun b x => small Boot.program x b)
  rw [Boot.base] at h
  rw [payload,Install.payload,Track.Alphabet.program_length,Track.Alphabet.size,Boot.base]
  exact Nat.mul_le_mul_left _ h

theorem sourceBound : ((List.ofFn source.rules).map List.length).sum≤515399221304 := by
  rw [rules,Track.Shape.total]
  have := payloadBound
  omega

variable {m : Nat} (p : Table m) (s : State m)

def seed := Install.seed Boot.alphabet Boot.program (Boot.initial p s)
def board := encoding.row (seed p s)

theorem inputBound : (seed p s).length≤515400531968*Boot.ceiling m s.x s.y := by
  have h := Boot.alphabet.literal_bound (controller Boot.program) (Boot.cells p s)
  have l : Boot.alphabet.size (controller Boot.program)≤64424902656 := by
    have u := payloadBound
    rwa [payload,Install.payload,Track.Alphabet.program_length] at u
  rw [Boot.base,Nat.mul_comm _ (Boot.alphabet.size (controller Boot.program)+20*8192),
    ←Nat.mul_assoc] at h
  exact Nat.le_trans h (Nat.mul_le_mul (by omega) (Boot.cellBound p s))

theorem perpetual : ¬Halts CTS.next CTS.halted (CTS.initial source (seed p s)) :=
  Install.perpetual Boot.alphabet Boot.program (Boot.initial p s)

theorem openings (n : Nat) : ∃t,Track.Contact.Open 8 depth (board p s) n t :=
  Install.openings Boot.alphabet Boot.program (Boot.initial p s) n

theorem commands :
    let x := CTS.initial source (seed p s)
    let h := Halts (Two.step p) (Two.stopped p) s
    ((∃t,0<(watch 12 x init t).2.hits) ↔ h) ∧ (Accumulates 12 x init ↔ h) := by
  have a := Install.commands Boot.alphabet Boot.program (Boot.initial p s)
  rw [height] at a
  exact ⟨a.1.trans (Boot.correct p s),a.2.trans (Boot.correct p s)⟩

theorem moving :
    (∃n t,Ring 12 8 depth (board p s) n t) ↔ Halts (Two.step p) (Two.stopped p) s := by
  have a := (Install.moving Boot.alphabet Boot.program (Boot.initial p s)).1
  rw [height] at a
  exact a.trans (Boot.correct p s)

theorem recurring :
    Often 12 8 depth (board p s) ↔ Halts (Two.step p) (Two.stopped p) s := by
  have a := (Install.moving Boot.alphabet Boot.program (Boot.initial p s)).2
  rw [height] at a
  exact a.trans (Boot.correct p s)

end Compact

end Rule30.DoubleRelay.Bobbin.Script.Latch
