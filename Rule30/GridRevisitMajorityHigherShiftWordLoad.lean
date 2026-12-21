import Rule30.GridRevisitMajorityHigherShiftWordCheck

/-!
The triangular encoder can inspect an empty launcher. Its word
is independent of all the actual control pins. A specified vector
of tick-zero payload cells controls the stationary alarm.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Word
open RingScan (Tape)
open HiddenTile.Register (detector)
open LampStop.Borrow.Script (Job)
set_option maxHeartbeats 1100000
set_option Elab.async false

def Same (F G : List Bool → Row) (t r : Nat) (v : List Job) :=
  ∀w k,F w (pin t r v w.length k)=G w (pin t r v w.length k)

def baseline (G : List Bool → Row) (t r : Nat) (v : List Job) (n : Nat) : Tape :=
  fun j=>G (List.replicate n false) (pin t r v n j)

variable {F G : List Bool → Row} {t r n k : Nat} {v : List Job} {u w z : List Bool} {b : Bool}

theorem Same.append (d : Same F G t r v) (s : Tape) (u : List Bool) (m : Nat)
    (a : u.length+m=n) :
    Word.append F t r v n s u m=Word.append G t r v n s u m := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
    have h := d (u++false::List.replicate m false) u.length
    rw [show (u++false::List.replicate m false).length=n by simp;omega] at h
    rw [Word.append,Word.append,select,select,h]
    exact ih _ (by simp;omega)

theorem Placed.input (h : Placed F t r v) (d : Same F G t r v) (s : Tape) (n : Nat) :
    let w := encode G t r v n s
    w.length=n ∧ ∀j<n,F w (pin t r v n j)=s j := by
  rw [encode,←d.append s [] n (by simp)]
  exact h.load n s

theorem Placed.raw (h : Placed F t r v) (d : Same F G t r v) (s : Tape) (l : k<n) :
    differs F t r v (encode G t r v n s) k ↔ baseline G t r v n k≠s k := by
  have g := d (List.replicate n false) k
  rw [List.length_replicate] at g
  obtain ⟨p,q⟩ := h.input d s n
  simp only [differs,p,q k l,baseline,g]

theorem Placed.read (h : Placed F t r []) (d : Same F G t r [])
    (g : ∀w,Installed (F w) b t r w []) (n : Nat) (s : Tape) (i : Nat) :
    let w := encode G t r [] n s
    detector.fires (run (F w) i) ↔ i=alarm t r (List.replicate n false) [] ∧
      ((∃j,j<n ∧ baseline G t r [] n j≠s j) ∨ b=true) := by
  dsimp only
  rw [h.alarmAt (g _),(h.input d s n).1]
  have a : alarm t r (encode G t r [] n s) []=alarm t r (List.replicate n false) [] := by
    simp only [alarm,deadline,finishAt,duration,age,(h.input d s n).1,List.length_replicate]
  rw [a]
  refine and_congr_right fun _=>or_congr ?_ Iff.rfl
  exact exists_congr fun j=>and_congr_right fun l=>h.raw d s l

theorem Placed.breakAt (h : Placed F t r v) (d : Same F G t r v)
    (g : ∀w,Installed (F w) false t r w v) (s : Tape) (e : k<n)
    (a : ∀j<k,baseline G t r v n j=s j) (c : baseline G t r v n k≠s k) :
    let w := encode G t r v n s
    let x := run (F w) t
    let p := origin t r w v
    let u := beginAt r+2*k
    (∀i<u,¬broken x p i) ∧ broken x p u ∧
      (run x (u+1) (p-↑(u+1:Nat)),run x (u+1) (p-↑(u+1:Nat)+1))=(true,false) := by
  refine h.trigger (g _) (by rw [(h.input d s n).1];exact e) ?_ ((h.raw d s e).mpr c)
  intro j l f
  exact ((h.raw d s (by omega : j<n)).mp f) (a _ l)

end Rule30.Grid.Revisit.Majority.Higher.Shift.Word
