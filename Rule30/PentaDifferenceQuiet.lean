import Rule30.PentaDifferenceBoard

/-! With no disagreement every station remains in its own moving
17-clock for all time. The entire receiver then stays on the same
period-26 lane. This also treats infinite streams of equal pairs. -/
namespace Rule30.Penta.Slant.Difference
open HiddenTile
open HiddenTile.Pace hiding phase
open HiddenTile.Pace.Piece
open HiddenTile.Balance (blanks plain detector)
set_option Elab.async false

def Quiet (s : Stream) := ∀ i,diff (s i)=false
def First (s : Stream) (i : Nat) := diff (s i)=true ∧ ∀ j<i,diff (s j)=false
def track (m : Nat) := blanks m++[middle]

theorem spanTrack (m : Nat) : Pace.width (track m)=78*(m+1) := by
  rw [track,width_append,(plain _).1,show Pace.width [middle]=78 by decide];omega

theorem idleFloor (s : Stream) (m : Nat) : Cold (row s) 90 0 (track m) :=
  Buffer.flat (fun _ h => if_pos h) m

theorem tailPair {x : Row} {j : Int} {p : Nat} {bs : List Piece}
    (h : Cold x j p bs) (l : bs≠[]) :
    Strip x (j-↑(Pace.width bs)) 2 (clock false (p+Pace.offset bs)%4) := by
  induction bs generalizing p j with
  | nil => contradiction
  | cons b bs ih =>
    rw [Cold] at h
    rw [Pace.width,Pace.offset,←Nat.add_assoc,
      show j-↑(span b+Pace.width bs)=j-↑(span b)-↑(Pace.width bs) by omega]
    by_cases z : bs=[]
    · subst bs
      rw [Pace.width,Pace.offset,Int.natCast_zero,Int.sub_zero,Nat.add_zero]
      exact piecePair h.1
    exact ih h.2 z

theorem pairFrom {s : Stream} {t i : Nat}
    (h : Cold (Ruler.frame (row s) t) (edge (i+1)) t (idleStage (s i).1)) :
    Strip (Ruler.frame (row s) t) (edge i) 2 (clock false t%4) := by
  have d := sizeStage (s i).1
  have z : idleStage (s i).1≠[] := by
    intro e
    rw [e,Pace.width] at d
    omega
  have a := tailPair h z
  rw [show edge (i+1)-↑(Pace.width (idleStage (s i).1))=edge i by unfold edge;omega,
    clock,show (t+Pace.offset (idleStage (s i).1))%17=t%17 by omega] at a
  exact a

variable {s : Stream}

theorem Quiet.idle (e : Quiet s) (t i : Nat) :
    Cold (Ruler.frame (row s) t) (edge (i+1)) t (idleStage (s i).1) := by
  induction t generalizing i with
  | zero => rw [Ruler.origin];exact start s i (e i)
  | succ t ih => exact (ih i).next (pairFrom (ih (i+1)))

theorem Quiet.unchanged (e : Quiet s) (t m : Nat) :
    Cold (Ruler.frame (row s) t) 90 t (track m) := by
  induction t with
  | zero => rw [Ruler.origin];exact idleFloor s m
  | succ t ih => exact ih.next (pairFrom (e.idle t 0))

theorem quietRelease (e : Quiet s) (t : Nat) : ¬detector.fires (run (row s) t) := by
  rw [Balance.fires]
  exact (e.unchanged t (t+1)).clear _ (by rw [spanTrack];omega) (by omega)

set_option maxHeartbeats 3000000 in
theorem middleBits : ∀ t : Fin 17, ∀ i : Fin 78,
    (body middle t.val).testBit i.val=lane false t.val (↑i.val-78) := by decide +kernel

theorem atMiddle {x : Row} {j i : Int} {p : Nat}
    (z : Strip x (j-78) 78 (body middle p)) (l : j-78≤i) (b : i<j) :
    x i=lane false p (i-j) := by
    let u : Fin 78 := ⟨(i-j+78).toNat,by omega⟩
    have f := z u.val u.isLt
    have g := middleBits ⟨p%17,by omega⟩ u
    dsimp only [body,lane] at g
    rw [Nat.mod_mod,clock_mod,show (↑u.val:Int)-78=i-j by unfold u;dsimp;omega] at g
    rw [show j-78+↑u.val=i by unfold u;dsimp;omega] at f
    exact f.trans g

theorem under {x : Row} {j i : Int} {m p : Nat} (h : Cold x j p (track m))
    (l : j-78*↑(m+1)≤i) (b : i<j) : x i=lane false p (i-j) := by
  induction m generalizing j with
  | zero =>
    exact atMiddle h.1 (by omega) b
  | succ m ih =>
    rw [track,blanks,List.replicate_succ,List.cons_append,Cold] at h
    by_cases a : i<j-78
    · have c : Cold x (j-78) p (track m) := h.2
      rw [ih c (by omega) a,lane,lane,show (i-(j-78))%26=(i-j)%26 by omega]
    exact atMiddle h.1 (by omega) b

def reading (j : Int) (t : Nat) := lane false t (j-↑t-90)

theorem steady (e : Quiet s) (t : Nat) (j : Int) (h : j<90) :
    run (row s) t j=reading j t := by
  have u := under (e.unchanged t (t+(-j).toNat+1)) (i:=j-↑t) (by omega) (by omega)
  rwa [Ruler.frame,Int.sub_add_cancel] at u

end Rule30.Penta.Slant.Difference
