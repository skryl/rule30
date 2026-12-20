import Rule30.LampStopBorrowToggleContactStrideBoard

/-!
A whole program prefix executes at each restored contact. The input
for each program is produced inside the orbit. The observation
window bounds the time relative to that contact, not the number
of visits. The program and both detector positions translate together.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Stride
open Ruler (frame)
open LampStop.Borrow.Toggle
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000

variable {x y : Row} {n k N r i : Nat} {v b : Bool} {g : Write.Script}

private def extension (x y : Row) (N : Nat) : Row := fun i =>
  if i<7-↑N then Contact.launch y i else x i

private theorem enlarged (h : Snapshot x y N b) : Contact.Landed (extension x y N) y b 0 := by
  refine ⟨fun t l => by omega,?_,?_⟩
  · intro j l
    rw [Rule30.run,extension]
    split
    · rfl
    exact h.2 _ (by omega) l
  rw [Rule30.run,extension,if_neg (by omega)]
  exact h.1

private theorem agree (y : Row) (t : Nat) (u : t+43≤N) (j : Int) (l : -36≤j) :
    Rule30.run x t j=Rule30.run (extension x y N) t j := by
  apply light_cone
  intro p s _
  rw [extension,if_neg (by omega)]

theorem Snapshot.live (h : Snapshot x (Contact.script g) N b) (u : 140+288*i≤N) :
    Rule30.run x (97+288*i) (-19)=Write.state g b i := by
  rw [agree (N:=N) (Contact.script g) _ (by omega) _ (by omega)]
  exact (enlarged h).live i

theorem Snapshot.event (h : Snapshot x (Contact.script g) N b) (t : Nat) (u : t+43≤N) :
    Probe.detector.fires (Rule30.run x t) ↔
      ∃m,t=97+288*m+96 ∧ g m=.read ∧ Write.state g b m=true := by
  rw [←show Probe.detector.fires (Rule30.run (extension x (Contact.script g) N) t) ↔
      ∃m,t=97+288*m+96 ∧ g m=.read ∧ Write.state g b m=true from (enlarged h).infinite t,
    Probe.fires,Probe.fires]
  apply forall_congr'
  intro j
  rw [agree _ _ u _ (by omega)]

theorem Snapshot.first (h : Snapshot x (Contact.script Contact.listen) N b) (u : 236≤N) :
    Probe.detector.fires (Rule30.run x 193) ↔ b=true := by
  rw [h.event _ (by omega)]
  simp only [Contact.retained,Contact.listen,true_and]
  exact ⟨fun ⟨_,_,p⟩ => p,fun e => ⟨0,rfl,e⟩⟩

theorem observe (x : Row) (r u t : Nat) :
    Rule30.run (frame (Rule30.run x r) u) t=view (Rule30.run x (r+u+t)) u := by
  funext j
  have a : frame (Rule30.run x r) u=view (Rule30.run (Rule30.run x r) u) u := by
    funext k
    rw [frame,view,Int.add_comm k]
  rw [a,←run_add]
  have f := congrFun (focus (Rule30.run x (r+u)) (↑u) t) (j-↑t)
  rw [frame,Int.sub_add_cancel,view,frame,←run_add,show ↑u+(j-↑t)+↑t=(↑u:Int)+j by omega] at f
  exact f

theorem Rig.raw (h : Rig x (Contact.script g) r N n v) (l : k≤n) (u : 140+288*i≤N) :
    Rule30.run x (r+stepTime N k+(97+288*i)) (↑(stepTime N k)-19)=
      Write.state g (decide (k=n) && !v) i := by
  have z := (h.visit l).live u
  rw [atCut,observe,view] at z
  exact z

theorem Rig.reports (h : Rig x (Contact.script g) r N n v) (l : k≤n) (t : Nat) (u : t+43≤N) :
    Probe.detector.fires (view (Rule30.run x (r+stepTime N k+t)) (stepTime N k)) ↔
      ∃m,t=97+288*m+96 ∧ g m=.read ∧ Write.state g (decide (k=n) && !v) m=true := by
  have z := (h.visit l).event t u
  rwa [atCut,observe] at z

theorem Rig.trigger (h : Rig x (Contact.script Contact.listen) r N n false)
    (l : k≤n) (u : 236≤N) :
    Probe.detector.fires (view (Rule30.run x (r+stepTime N k+193)) (stepTime N k)) ↔ k=n := by
  have z := (h.visit l).first u
  rwa [atCut,observe,Bool.not_false,Bool.and_true,decide_eq_true_eq] at z

theorem Rig.redirect (h : Rig x (Contact.script Contact.listen) r N n false)
    (l : i<n) (u : i+k≤n) (d : Bool) (g : 236≤N) :
    Probe.detector.fires (view (Rule30.run (modified x r N i d) (stepTime N k+193))
      (stepTime N (i+k))) ↔ (d ^^ decide (i+k=n))=true := by
  have z := (h.rewrite l d u).first g
  rw [output,Bool.not_false,Bool.and_true] at z
  have a : ∀x : Row,∀t : Nat,∀j : Int,
      Rule30.run (view x j) t=view (Rule30.run x t) j := by
    intro w t j
    funext m
    have q := congrFun (focus w j t) (m-↑t)
    rw [frame,Int.sub_add_cancel,view,frame,show j+(m-↑t)+↑t=j+m by omega] at q
    exact q
  rw [a,←show Rule30.run (modified x r N i d) 0=modified x r N i d from rfl,
    observe,Nat.zero_add] at z
  have q : ∀y : Row,view (view y (stepTime N k)) (stepTime N i)=view y (stepTime N (i+k)) := by
    intro y
    funext t
    rw [view,view,view,stepTime,stepTime,stepTime,Nat.mul_add,Int.natCast_add]
    congr 1
    omega
  rwa [q] at z

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Stride
