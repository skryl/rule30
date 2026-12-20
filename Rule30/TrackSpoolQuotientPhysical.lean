import Rule30.TrackSpoolQuotientProbe
import Rule30.TrackSpoolQuotientTapRun

/-!
All output bits of a quotient order occur at a fixed pitch. Every
observed slot is one actual Rule 30 cell. The observer never measures
an incoming delay or selects an address according to the branch.
-/
namespace Rule30.TrackSpool.Quotient
open LampStop
open LampStop.Octave (Op Edge flow execute tape tape_append)
variable {x y : Row} {j : Int} {q q' : S} {v : List Op} {w : Tape}

theorem show_slot (k : S) (b last : Bool) (h : Edge x j .a q)
    (u : ∀r,r<j → x r=tape j (slot k b last) y r) :
    run x 28479 (j-9796)=(b && decide (q=k)) := by
  simp only [slot,List.append_assoc,tape_append] at u
  obtain ⟨a,d⟩ := flow h u
  rw [(rotations k).1] at a d
  rw [show j-1224*↑(8:Nat)=j-9792 by omega] at a d
  simp only [tape] at d
  have g := Tap.shows a d
  rw [←run_add,show j-9792-4=j-9796 by omega] at g
  simp only [((rotations k).2.2 q).2.1] at g
  exact g

theorem Trace.display (t : Trace q v q' w) (h : Edge x j .a q)
    (u : ∀r,r<j → x r=tape j v y r) :
    read x j w.length=w := by
  induction t generalizing x j with
  | nil => rfl
  | cons k b last t ih =>
    rw [List.length_cons,read]
    simp only [tape_append] at u
    rw [show_slot k b last h u]
    obtain ⟨a,d⟩ := flow h u
    rw [size_slot,slot_ok] at a
    rw [size_slot] at d
    rw [show j-1224*↑(18:Nat)=j-22032 by omega] at a d
    exact congrArg (List.cons _) (ih a d)

def viewport (x : Row) (j : Int) (a n : Nat) :=
  read (run x (3552*(8*n+23))) (j-1224*↑(8*n+23:Nat)) ((a+2)*n)

theorem output_read (d : S) (a : Nat) (w : Tape)
    (h : Edge x j .a 0) (u : ∀r,r<j → x r=tape j (script d a w) y r) :
    viewport x j a w.length=output d.val a w := by
  simp only [script,tape_append] at u
  obtain ⟨p,g⟩ := flow h u
  rw [header_read,header_size] at p
  rw [header_size] at g
  have v := (body_read d a (branch d.val w) w).display p g
  rw [size] at v
  exact v

theorem at_site (d : S) (a : Nat) (w : Tape) (k : Nat) (r : k<(a+2)*w.length)
    (h : Edge x j .a 0) (u : ∀i,i<j → x i=tape j (script d a w) y i) :
    (output d.val a w)[k]?=some
      (run x (3552*(8*w.length+23)+(63936*k+28479))
        (j-1224*↑(8*w.length+23:Nat)-22032*↑k-9796)) := by
  rw [←output_read d a w h u,viewport,positions _ _ _ _ r,←run_add]

end Rule30.TrackSpool.Quotient
