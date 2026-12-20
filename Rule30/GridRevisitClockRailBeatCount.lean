import Rule30.GridRevisitClockRailBeatStock

/-!
From a pulse-and-digit value k, the same absolute site gives k
undisturbed beats and then a first 101 starting at 12k+4.
The first anomalous bit is the final one of that word.
-/
namespace Rule30.Grid.Revisit.ClockRail.Beat
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open LampStop.Quint
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8200

variable {x : Tape} {n i k t : Nat} {r : Digit.D} {b : Bool}

structure Live (x : Tape) (n k : Nat) : Prop where
  pos : 2≤n
  digits : ∃ (i : Nat) (r : Digit.D) (b : Bool), k=5*i+r.val ∧ Digit.Ready x n i r b
  feed : drop x n=stock

theorem Live.window (h : Live x n k) : Window x n 12 Digit.word.testBit :=
  (Stage.unpack (h.feed.trans supply)).1

theorem Live.next (h : Live x n (k+1)) :
    Live (steps x 12) (n+12) k := by
  obtain ⟨i,r,b,e,g⟩ := h.digits
  obtain ⟨y,z⟩ := Digit.down h.pos g (h.feed.trans supply) (by omega)
  refine ⟨by omega,⟨_,_,_,?_,y⟩,z⟩
  by_cases a : r=0
  · subst r
    simp [Digit.prev] at *;omega
  rw [show (r==0)=false from beq_eq_false_iff_ne.mpr a]
  have q : r.val≠0 := fun hz => a (Fin.ext hz)
  simp only [Digit.prev,Bool.toNat_false];omega

theorem Live.later (h : Live x n k) (a : i≤k) :
    Live (steps x (12*i)) (n+12*i) (k-i) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    have y := ih (by omega)
    rw [show k-i=(k-(i+1))+1 by omega] at y
    rw [Nat.mul_succ,steps_add,←Nat.add_assoc]
    exact y.next

def traceAt (x : Tape) (n t : Nat) := steps x t (n+t-1)

theorem Live.quiet (h : Live x n k) (l : t<12*k) : traceAt x n t=normal t := by
  let i := t/12
  have a : i<k := by unfold i;omega
  have g := h.later (i:=i) (by omega)
  obtain ⟨u,r,b,e,p⟩ := g.digits
  have z := twelve (t:=t%12) (by have := g.pos;omega) p g.window (by omega) (by omega)
  rw [←steps_add,Nat.add_assoc,show 12*i+t%12=t by unfold i;omega,normal,Nat.mod_mod] at z
  exact z

theorem Live.last (h : Live x n k) (l : t<7) : traceAt x n (12*k+t)=halt t := by
  have g := h.later (Nat.le_refl k)
  obtain ⟨i,r,b,e,p⟩ := g.digits
  have e₁ : i=0 := by omega
  have e₂ : r=0 := Fin.ext (by change r.val=0;omega)
  subst i r
  have z := seven (by have := g.pos;omega) p g.window l
  rw [←steps_add,Nat.add_assoc] at z
  exact z

theorem Live.normal (h : Live x n k) (l : t<12*k+6) :
    traceAt x n t=Beat.normal t := by
  by_cases a : t<12*k
  · exact h.quiet a
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  have z : ∀j : Fin 6,halt j.val=Beat.normal j.val := by decide +kernel
  rw [h.last (by omega),z ⟨v,by omega⟩,Beat.normal,Beat.normal,
    show (12*k+v)%12=v%12 by omega]

theorem Live.breaks (h : Live x n k) :
    traceAt x n (12*k+6)=true ∧ Beat.normal (12*k+6)=false := by
  rw [h.last (by decide),Beat.normal,show (12*k+6)%12=6 by omega]
  decide

def hit (f : Nat → Bool) (t : Nat) :=
  f t=true ∧ f (t+1)=false ∧ f (t+2)=true

theorem silent (t : Nat) : ¬hit normal t := by
  have h : ∀i : Fin 12,¬hit normal i.val := by unfold hit;decide +kernel
  have g := h ⟨t%12,by omega⟩
  simp only [hit,normal,Nat.mod_mod,show (t%12+1)%12=(t+1)%12 by omega,
    show (t%12+2)%12=(t+2)%12 by omega] at *
  exact g

theorem Live.first (h : Live x n k) :
    hit (traceAt x n) (12*k+4) ∧ ∀t<12*k+4,¬hit (traceAt x n) t := by
  constructor
  · rw [hit,Nat.add_assoc _ 4 1,Nat.add_assoc _ 4 2,
      h.last (by decide),h.last (by decide),h.last (by decide)]
    decide
  intro t a
  rw [hit,h.normal (by omega),h.normal (by omega),h.normal (by omega)]
  exact silent t

end Rule30.Grid.Revisit.ClockRail.Beat
