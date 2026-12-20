import Rule30.TrackSpoolQuotientLinkCut

/-!
Removing a single generated survivor at the pair phase clears the
corresponding second output, changes all later grouping to the opposite
phase, and turns a silent run into a detected run. No intervention is
part of the simulation. This is a causal test on its physical output.
-/
namespace Rule30.TrackSpool.Quotient.Link
open LampStop
open HiddenTile.Register (detector)
open Grid.Revisit.PhaseCounter

def altered (w : Tape) (i l : Nat) := Tap.changed (pivot w i) (port w.length l)

def trial (w : Tape) (i l t : Nat) : Row :=
  if t<tickAt w.length i then run (board w) t else run (altered w i l) (t-tickAt w.length i)

theorem only (w : Tape) (i l : Nat) (j : Int) :
    trial w i l (tickAt w.length i) j≠run (board w) (tickAt w.length i) j ↔
      j=site w.length l := by
  rw [trial,if_neg (by omega),Nat.sub_self,run,altered,Tap.changed,pivot,
    ←run_add,Wheel.Edit.flip,HiddenTile.Cascade.set]
  by_cases h : j=site w.length l <;> simp [site,tickAt] at h ⊢ <;> simp [h]

variable {w : Tape} {u v : List Cell}

theorem Present.shifted (h : Present w u v) :
    trial w u.length v.length (tickAt w.length u.length+7104) (site w.length v.length-2448)=false ∧
    ∀f, read f (trial w u.length v.length (tickAt w.length u.length+440385))
      (port w.length v.length-151776) v.length=axis f 2 v := by
  obtain ⟨a,d⟩ := h.installed
  unfold Octave.west at d
  rw [List.length_cons,rest_size] at d
  obtain ⟨x,k,s⟩ := swapped (v:=v) a d
  simp only [trial,show ¬tickAt w.length u.length+7104<tickAt w.length u.length by omega,
    show ¬tickAt w.length u.length+440385<tickAt w.length u.length by omega,if_false,
    Nat.add_sub_cancel_left]
  rw [site,show port w.length v.length-4-2448=port w.length v.length-2452 by omega]
  simp only [Octave.tape_append] at s
  exact ⟨x,fun f => all f k s⟩

theorem Present.louder (h : Present w u v) (t : Nat) :
    detector.fires (run (altered w u.length v.length) t) ↔
      t+tickAt w.length u.length=Dock.date (duration w.length) := by
  have y := split w u v h.1
  have g := Octave.diagnostic (u:=true) 0 (front w u) (rest v)
    (front_step w u h.active.1) t
  rw [show Tap.target true=1 by rfl,rest_step v h.active.2.2,eq_self,and_true,←y,date,front_size] at g
  rw [Octave.switched,←y,date,front_size,rest_size] at g
  exact g

theorem Present.detect (h : Present w u v) (t : Nat) :
    detector.fires (trial w u.length v.length t) ↔ t=Dock.date (duration w.length) := by
  rw [trial]
  split
  · have z := congrArg List.length (split w u v h.1)
    rw [size,List.length_append,front_size,List.length_cons,rest_size] at z
    have k : t<Dock.date (duration w.length) := by unfold Dock.date HiddenTile.Turn.report duration tickAt begin at *;omega
    exact iff_of_false (h.silent t) (by omega)
  rw [h.louder,Nat.sub_add_cancel (by omega)]

theorem cause (h : Present w u v) :
    let t := tickAt w.length u.length
    let j := site w.length v.length
    let z := trial w u.length v.length
    run (board w) t j=true ∧
      (∀r,z t r≠run (board w) t r ↔ r=j) ∧
      run (board w) (t+7104) (j-2448)=true ∧ z (t+7104) (j-2448)=false ∧
      (∀s,¬detector.fires (run (board w) s)) ∧
      (∀s,detector.fires (z s) ↔ s=Dock.date (duration w.length)) := by
  exact ⟨h.normal_pair.1,only w _ _,h.normal_pair.2,h.shifted.1,h.silent,h.detect⟩

end Rule30.TrackSpool.Quotient.Link
