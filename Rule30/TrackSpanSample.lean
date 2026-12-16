import Rule30.TrackSpanScale

namespace Rule30.TrackSignal.Span
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock raw shape)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! A single tap at a location fixed by the header and the
low set-bit index. Empty and high share the same tap value.
The most significant position resolves that ambiguity. -/

variable (P : Word)

def ray (j : Nat) := (clock P).tap (j+1)
def sample (j : Nat) (x : Row) :=
  x (ray P j)==(clock P).row (age j []) (ray P j)
def done (j m : Nat) (x : Row) := sample P j x && decide (m=j+2)

theorem query (j : Nat) (w : Word) :
    sample P j ((clock P).row (age j w))=w.headD true := by
  have e : age j w=age j []+2^(j+1)*body w := by
    rw [age,age,Queue.Binary.body,Nat.pow_succ,Nat.mul_assoc,Nat.mul_add]
    omega
  rw [sample,ray,e,Clock.stride]
  cases w with
  | nil => simp [Queue.Binary.body]
  | cons b w =>
    cases b
    · rw [Queue.Binary.body,Bool.toNat_false,decide_eq_true (by omega),Bool.xor_true]
      cases (clock P).row (age j []) ((clock P).tap (j+1)) <;> rfl
    rw [Queue.Binary.body,Bool.toNat_true,decide_eq_false (by omega),Bool.xor_false]
    simp

theorem inspect {w : Word} (l : Closed w) (j : Nat) :
    done P j (age j w).log2 ((clock P).row (age j w))=true ↔ w=[] := by
  rw [done,query]
  cases w with
  | nil => simp [bare]
  | cons b w =>
    rw [top l]
    cases w with
    | nil =>
      have e : b=false := by
        rcases l with h|⟨z,h⟩
        · cases h
        cases z with
        | nil => exact (List.cons.inj h).1
        | cons x z => simp at h
      rw [e];simp
    | cons x w => simp

end Rule30.TrackSignal.Span
