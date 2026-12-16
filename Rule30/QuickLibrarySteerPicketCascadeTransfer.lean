import Rule30.QuickLibrarySteerPicketCascadeLive

namespace Rule30.Quick.Seven.Library.Steer.Picket.Cascade
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

def phase (i n : Nat) := 13+((i-13+n)%2)
def receive (a b : Bool) := !a && b
def station (a b : Bool) := if receive a b then 8 else if a then 14 else 13

variable {x : Row} {i : Nat} {a b : Bool}

theorem Page.after (h : Page x i) (r : i=13 ∨ i=14) (n : Nat) :
    Page (run x (4*n)) (phase i n) := by
  induction n with
  | zero =>
    rw [show phase i 0=i by unfold phase;omega];exact h
  | succ n ih =>
    have p := ih.progress.2.2.1 (by unfold phase;omega)
    rw [Nat.mul_succ,run_add]
    rw [show successor (phase i n)=phase i (n+1) by
      unfold successor phase;split <;> omega] at p
    exact p

theorem Node.later (h : Node x a b 0) (g : receive a b=false)
    (n : Nat) (l : length a b≤n) :
    Page (run x (4*n)) (phase (dest a b) (n-length a b)) := by
  have r : dest a b=13 ∨ dest a b=14 := by
    cases a <;> cases b <;> first | decide | contradiction
  have p := ((h.at _ (Nat.le_refl _)).last.after r (n-length a b))
  rw [←run_add,show 4*length a b+4*(n-length a b)=4*n by omega] at p
  exact p

theorem Node.ninth (h : Node x a b 0) :
    Page (run x 36) (station a b) := by
  cases g : receive a b
  · have p := h.later g 9 (by cases a <;> cases b <;> decide)
    rw [show phase (dest a b) (9-length a b)=station a b by
      cases a <;> cases b <;> first | decide | contradiction] at p
    exact p
  cases a <;> cases b <;> first | contradiction | exact (h.at 9 (Nat.le_refl _)).last

theorem Node.waiting (h : Node x a b 0) (n : Nat) (l : n<9 ∨ receive a b=false) :
    run x (4*n) 2=true ∧ run x (4*n) 9=true := by
  by_cases q : n<length a b
  · have p := (h.at n (by omega)).move q
    exact ⟨p.1,p.2.1⟩
  have g : receive a b=false := by
    rcases l with l|l
    · cases a <;> cases b <;> first | rfl | exact False.elim (q l)
    exact l
  have p := (h.later g n (by omega)).progress
  exact ⟨p.1,p.2.1.trans (decide_eq_true (by unfold phase;omega))⟩

theorem Node.middle (h : Node x a b 0) :
    (∀n<9,run x (4*n) 9=true) ∧ run x 36 9= !(receive a b) := by
  refine ⟨fun n l => (h.waiting n (Or.inl l)).2,?_⟩
  exact h.ninth.progress.2.1.trans (by cases a <;> cases b <;> decide)

theorem Node.delivered (h : Node x a b 0) (g : receive a b=true) :
    trip x 20 := by
  have p := h.ninth
  rw [station,g,if_pos rfl] at p
  have m : Marker (run x 36) 11 := by
    have t := p.progress.2.2.2 false (by decide)
    rw [show setPin (run x 36) false=run x 36 by funext i;simp [setPin]] at t
    exact t
  have r := m.tripAt (by decide)
  constructor
  · intro k l
    by_cases a : k<9
    · exact (h.waiting _ (Or.inl a)).1
    rw [show 4*k=36+4*(k-9) by omega,run_add]
    exact r.1 _ (by omega)
  rw [show 4*20=36+4*11 by decide,run_add]
  exact r.2

theorem Node.detect (h : Node x a b 0) :
    answer x (if receive a b then 20 else 255) := by
  cases g : receive a b
  · change ∀t,¬alarm x t
    intro t
    exact h.head.beforeTrip (n:=t+1) (fun k _ => (h.waiting k (Or.inr g)).1) t (by omega)
  exact h.head.first (h.delivered g)

theorem Node.flip (h : Node x a b 0) :
    answer (setPin (run x 36) true) (if receive a b then 255 else if a then 12 else 8) := by
  have p := h.ninth.progress.2.2.2 true (by cases a <;> cases b <;> decide)
  cases a <;> cases b <;> exact p.result (by decide)

theorem Node.listens (h : Node x a b 0) (g : receive a b=false)
    (n : Nat) (l : 9≤n) :
    answer (setPin (run x (4*n)) true)
      (if phase (dest a b) (n-length a b)=13 then 8 else 12) := by
  have t : length a b≤9 := by cases a <;> cases b <;> decide
  have p := h.later g n (by omega)
  have r : phase (dest a b) (n-length a b)=13 ∨
      phase (dest a b) (n-length a b)=14 := by unfold phase;omega
  rcases r with r|r <;> rw [r] at p ⊢ <;>
    exact (p.progress.2.2.2 true (by decide)).result (by decide)

end Rule30.Quick.Seven.Library.Steer.Picket.Cascade
