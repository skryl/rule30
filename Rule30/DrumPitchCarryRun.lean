import Rule30.DrumPitchCarryCoordinates

/-! Every physical slot supplies its own next pin from the selected real lamp. Each slot also updates the carry packet. -/
namespace Rule30.DrumPitch.Carry
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Penta Two.Feedback

variable (p : Policy) (n : Nat) (q b : Bool) (tail : Row) (j : Nat)

theorem epoch : Live p n j (stage (row p n q b tail) (due n j))
    (state p q b j).1 (state p q b j).2 := by
  rw [location]
  exact (live p n q b tail).epoch j

theorem arrival : Tern.pin (row p n q b tail) (due n j)=(state p q b j).2 := by
  rw [← pinAt]
  exact (epoch p n q b tail j).arrival

theorem restored : Tern.holds (row p n q b tail) (due n j) (Tern.phase (state p q b j).1) :=
  (display ..).mpr (epoch p n q b tail j).packet

theorem observe (i : Nat) (l : i<5*(n+1)) :
    let x := row p n q b tail
    let k := due n j+i
    Tern.pin x k=(if i=0 then (state p q b j).2 else false) ∧
      ∀s,Tern.holds x k s →
        Tern.lamp x k=Cord.beam (Tern.pin x k) s ∧
        Tern.holds x (k+1) (Five.act (Tern.pin x k) s) := by
  have z := ((live p n q b tail).epoch j).inside i l
  rw [← stepBy_add,← location] at z
  have a := z.1
  rw [pinAt] at a
  refine ⟨a,?_⟩
  intro s v
  have w := z.2 s ((display ..).mp v)
  rw [probeAt,← rowStep,← display] at w
  rw [a]
  exact w

theorem saved (i : Nat) (l : i<5*(n+1)) :
    Tern.holds (row p n q b tail) (due n j+(i+1))
      (Five.eval ((state p q b j).2::Pitch.zeros i) (Tern.phase (state p q b j).1)) := by
  induction i with
  | zero =>
    have a := observe p n q b tail j 0 (by omega)
    have w := a.2 _ (restored p n q b tail j)
    rw [a.1] at w
    exact w.2
  | succ i ih =>
    have a := observe p n q b tail j (i+1) l
    have w := (a.2 _ (ih (by omega))).2
    rw [a.1,if_neg (by omega)] at w
    rw [Pitch.addZeros,show (state p q b j).2::(Pitch.zeros i++Pitch.zeros 1)=
      ((state p q b j).2::Pitch.zeros i)++[false] by rfl,Five.compose]
    exact w

theorem emits (k : Nat) (l : k≤n) (r : Bool) :
    Tern.lamp (row p n q b tail) (issue n j k r)=bit r (state p q b j).1 (state p q b j).2 := by
  have a := ((live p n q b tail).epoch j).show l r
  rw [← stepBy_add,← location,probeAt] at a
  exact a

theorem feedback (k : Nat) (l : k≤n) :
    let x := row p n q b tail
    Tern.pin x (due n (j+1))=Tern.lamp x (issue n j k (p j).1) ∧
    Tern.holds x (due n (j+1))
      (Tern.phase (update (p j).2 (state p q b j).1 (Tern.pin x (due n j)))) := by
  dsimp only
  rw [arrival,arrival,emits _ _ _ _ _ _ _ l]
  exact ⟨rfl,restored p n q b tail (j+1)⟩

end Rule30.DrumPitch.Carry
