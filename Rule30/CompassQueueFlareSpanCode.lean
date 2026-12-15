import Rule30.CompassQueueFlareSpanFeedRead

/-! The optional common receiver also gives a finite-periodic
encoding. Only the leading bit of the two-word test varies. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Span.Feed
open Pulse (Word)
open ForwardLoom.Switch (Tape)
open CTS (next initial)
open Prefix (alarm)

variable (v : Tape) (b : Bool)

theorem blank (i : Int) (h : coord v 63≤i) : arrange v b i=false := by
  have z := ray v b (i-coord v 35).toNat
  rw [show coord v 35+↑(i-coord v 35).toNat=i by unfold coord at *;omega] at z
  rw [z]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show fuel b<2^28 by cases b <;> decide)
    (Nat.pow_le_pow_right (by decide) (by unfold coord at *;omega)))

def width := (coord v 63-start v).toNat
def code : Encoding where
  left := ⟨List.ofFn (fun i : Fin 143 => bit (46-↑i.val)),by rw [List.length_ofFn];decide⟩
  right := Watched.code.right
  start _ := start v
  data w := List.ofFn fun i : Fin (width v) => arrange v (select w) (start v+↑i.val)

theorem placed (w : Word) :
    (code v).row w=arrange v (select w) := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i h
    rw [wall _ _ _ h]
    simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    apply Flare.same
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show start v+↑(i-start v).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [blank _ _ _ (by unfold width at h;omega)]
  have z (j : Nat) : Watched.code.right.read j=false := by simp [Watched.code,Period.read]
  exact z _

theorem turned :
    Copy.flip ((code v).row (input false)) (coord v 56)=(code v).row (input true) := by
  rw [placed,placed]
  exact common v

theorem correct :
    Halts next target.marked (initial program (input b)) ↔
      alarm.eventually ((code []).row (input b)) := by
  rw [placed]
  exact (Couple.Answer.simulation target).correct (starts b)

theorem vacant : ∀ t,¬alarm.fires (run ((code []).row []) t) := by
  rw [placed]
  exact silent

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Span.Feed
