import Rule30.LampStopBorrowToggleWriteSuffix

/-!
A generated flip record can enter in the middle of an instruction.
The two remaining flip records and the final hold deliver the bit to
any finite Write program. The detector is silent throughout this approach.
-/
namespace Rule30.LampStop.Borrow.Toggle.Write.Finite
open HiddenTile (Strip)
open Closed (strip)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def west (v : List Op) := strip (deck (source (.change flip :: v))) 6 (12*v.length+6)

variable {x : Row} {v : List Op} {s : Bool}

private theorem advance {g : Input} {n m : Nat}
    (h : Fits x (face (record g s n) (strip (deck g) n (m+1)))) :
    Fits (run x 24) (face (record g s (n+1)) (strip (deck g) (n+1) m)) := by
  apply step (w:=record g s n) _ (legal _ _ _)
  intro i l
  rw [h _ l,face]
  split
  · rename_i q
    rw [strip,prepare]
    exact aligned g s n _ _
      (face_sites _ (strip (deck g) (n+1) m))
      (face_sites _ (strip (deck g) (n+1) m))
      (fun j a => by rw [face,face,if_pos a,if_pos a]) i q
  · rename_i q
    rw [plant,if_neg q]

theorem progress (h : Fits x (face (pulse true s 1) (west v))) (n : Nat) (l : n≤6) :
    Fits (run x (24*n)) (face (record (source (.change flip :: v)) s (6+n))
      (strip (deck (source (.change flip :: v))) (6+n) (12*v.length+6-n))) := by
  induction n with
  | zero =>
    rw [Nat.add_zero,Nat.sub_zero,show record (source (.change flip :: v)) s 6=
      pulse true s 1 by cases s <;> rfl]
    exact h
  | succ n ih =>
    have z := ih (by omega)
    rw [show 12*v.length+6-n=12*v.length+6-(n+1)+1 by omega] at z
    rw [Nat.mul_succ,run_add,←Nat.add_assoc 6 n]
    exact advance z

theorem enter (h : Fits x (face (pulse true s 1) (west v))) :
    Fits (run x 144) (install v (!s)) := by
  have z := progress h 6 (by decide)
  rw [Nat.add_sub_cancel,show record (source (.change flip :: v)) s (6+6)=initial (!s)
      by cases s <;> rfl] at z
  have u := below [.change flip] v 0 (12*v.length)
  change strip (deck (source (.change flip :: v))) (6+6) (12*v.length)=_ at u
  rw [u] at z
  exact z

private theorem stripAt (h : Fits x (face (pulse true s 1) (west v))) (n : Nat) (l : n≤6) :
    Strip (run x (24*n)) (-23) 24 (record (source (.change flip :: v)) s (6+n)).bits := by
  intro i u
  rw [progress h n l _ (by omega)]
  exact face_sites _ _ _ u

private theorem mark (v : List Op) (s : Bool) (i : Fin 6) (r : Fin 24)
    (e : Probe.core (record (source (.change flip :: v)) s (6+i.val))
      (record (source (.change flip :: v)) s (6+i.val+1)) r.val=true) :
    i.val=2 ∧ r.val=0 := by
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega with rfl|rfl|rfl|rfl|rfl|rfl
  · have q := Probe.inside true s 1 r
    cases s <;> exact (Bool.false_ne_true (q.symm.trans e)).elim
  · have q := Probe.inside true s 2 r
    cases s <;> exact (Bool.false_ne_true (q.symm.trans e)).elim
  · have q := Probe.seam true s false r
    have u : (decide (r.val=0) && !(s ^^ true))=true := by cases s <;> exact q.symm.trans e
    exact ⟨rfl,of_decide_eq_true (Bool.and_eq_true_iff.mp u).1⟩
  · have q := Probe.inside false (s ^^ true) 0 r
    cases s <;> exact (Bool.false_ne_true (q.symm.trans e)).elim
  · have q := Probe.inside false (s ^^ true) 1 r
    cases s <;> exact (Bool.false_ne_true (q.symm.trans e)).elim
  · have q := Probe.inside false (s ^^ true) 2 r
    cases s <;> exact (Bool.false_ne_true (q.symm.trans e)).elim

theorem quiet (h : Fits x (face (pulse true s 1) (west v))) (t : Nat) (l : t<144) :
    ¬Probe.detector.fires (run x t) := by
  intro e
  have a := Probe.center e
  have z : t=48 := by
    have b := stripAt h (t/24+1) (by omega)
    rw [Nat.mul_succ,run_add,←Nat.add_assoc 6 (t/24)] at b
    rw [←Nat.div_add_mod t 24,run_add] at a
    have u := mark v s ⟨t/24,by omega⟩ ⟨t%24,by omega⟩
    simp only at u
    have m := u (by
      rw [Probe.core,List.all_eq_true]
      intro i f
      have g := List.mem_range.mp f
      apply beq_iff_eq.mpr
      rw [←Watch.read (legal _ _ _) (stripAt h (t/24) (by omega)) b
        (show t%24<24 by omega) g]
      exact a ⟨i,g⟩)
    omega
  subst t
  let p : List Op := .change flip :: v
  have ref : Fits (install p s) (install p s) := fun _ _ => rfl
  have u := reaches ref 8 (by unfold p;simp;omega)
  rw [show 12*p.length-8=12*v.length+6-2 by unfold p;simp;omega] at u
  have q : Probe.detector.fires (run (install p s) (24*8)) := by
    rw [Probe.fires]
    intro j
    rw [u _ (by omega),←progress h 2 (by decide) _ (by omega)]
    exact (Probe.fires _).mp e j
  obtain ⟨n,_,w,_⟩ := (exact_time ref _).mp q
  omega

end Rule30.LampStop.Borrow.Toggle.Write.Finite
