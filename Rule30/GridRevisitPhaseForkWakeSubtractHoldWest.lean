import Rule30.GridRevisitPhaseForkWakeSubtractHoldClock

/-!
The infinite preparation of the on-time blank tape uses only an
ultimately periodic western row. Each inverse tick is a four-state
machine driven by the desired next row. Repeating a state in the same
input phase establishes an explicit finite bound on the new period.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold
open Arithmetic (Tape Signal)
open LampStop.Octave.Half.Band (Clock)
open Loop (port due)
set_option maxRecDepth 4500
set_option maxHeartbeats 3500000

def Repeats (v : Tape) (a p : Nat) := ∀i,a≤i → v (i+p)=v i
def Periodic (v : Tape) := ∃a p,0<p ∧ Repeats v a p
def pairCode (v : Tape) (n : Nat) := 2*(v n).toNat+(v (n+1)).toNat

theorem pair_small (v : Tape) (n : Nat) : pairCode v n<4 := by
  unfold pairCode
  cases v n <;> cases v (n+1) <;> decide

theorem pair_equal {v : Tape} {a b : Nat} (h : pairCode v a=pairCode v b) :
    v a=v b ∧ v (a+1)=v (b+1) := by
  unfold pairCode at h
  exact (by decide : ∀x y z w : Bool,2*x.toNat+y.toNat=2*z.toNat+w.toNat →
    x=z ∧ y=w) _ _ _ _ h

variable {v : Tape} {a p : Nat}

theorem Repeats.more (h : Repeats v a p) (m i : Nat) (l : a≤i) :
    v (i+p*m)=v i := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,h _ (by omega),ih]

theorem backward (h : Repeats v a p) (l : 0<p) (s : Signal) :
    ∃b q,0<q ∧ b+q≤a+4*p ∧ Repeats (undo s v) b q := by
  let u := undo s v
  obtain ⟨i,j,g,f,w⟩ := Cascade.duplicate 4 (fun m=>pairCode u (a+p*m)) (fun _=>pair_small _ _)
  let b := a+p*i
  let q := p*(j-i)
  have e : b+q=a+p*j := by
    unfold b q
    rw [Nat.add_assoc,←Nat.mul_add,Nat.add_sub_of_le (by omega)]
  have z := pair_equal w
  rw [←e] at z
  have r (n : Nat) : u (b+n+q)=u (b+n) ∧ u (b+n+1+q)=u (b+n+1) := by
    induction n with
    | zero =>
      rw [Nat.add_zero,show b+1+q=b+q+1 by omega]
      exact ⟨z.1.symm,z.2.symm⟩
    | succ n ih =>
      rw [←Nat.add_assoc]
      refine ⟨ih.2,?_⟩
      rw [show b+n+1+1+q=b+n+q+2 by omega,show b+n+1+1=b+n+2 by omega]
      change undo s v (b+n+q+2)=undo s v (b+n+2)
      rw [undo,undo,show b+n+q+2=b+n+2+p*(j-i) by unfold q;omega,
        h.more _ _ (by unfold b;omega),show b+n+q+1=b+n+1+q by omega]
      change (v (b+n+2) ^^ (u (b+n+1+q) || u (b+n+q)))=(v (b+n+2) ^^ (u (b+n+1) || u (b+n)))
      rw [ih.2,ih.1]
  refine ⟨b,q,Nat.mul_pos l (by omega),?_,?_⟩
  · rw [e,Nat.mul_comm 4]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ f) _
  intro t lt
  have z := (r (t-b)).1
  rwa [Nat.add_sub_of_le lt] at z

theorem Periodic.rewind (h : Periodic v) (g : Clock) (t : Nat) :
    Periodic (Delay.rewind g t v) := by
  induction t generalizing v with
  | zero => exact h
  | succ t ih =>
    obtain ⟨_,_,l,e⟩ := h
    obtain ⟨b,q,f,_,r⟩ := backward e l (input g t)
    exact ih ⟨b,q,f,r⟩

theorem periodic : Periodic base := by
  have h : Periodic Odometer.blank := ⟨0,1,by decide,fun _ _ => rfl⟩
  unfold base target
  exact (h.rewind First.pad.guide 14).rewind idleClock (due 0)

theorem fixed :
    ∃a p : Nat,0<p ∧ ∀(k m : Nat) (c d : Bool) (i : Int),i<port-↑a →
      load k c (i-↑p)=load m d i := by
  obtain ⟨a,p,l,h⟩ := periodic
  refine ⟨a,p,l,?_⟩
  intro k m c d i f
  rw [load,load,fit,fit,if_pos (by omega),if_pos (by omega),
    show (port-1-(i-↑p)).toNat=(port-1-i).toNat+p by omega,h _ (by omega)]

theorem right (k : Nat) (c : Bool) (i : Int) (l : home 0 1≤i)
    (w : i≠query 0 (4*k)) :
    load k c i=(record false).testBit ((i-3159).toNat%12226) := by
  have a : port≤i := by unfold port;unfold home at l;omega
  rw [←(pin k c).2,HiddenTile.Relay.put,if_neg w,idle,fit,if_neg (by omega),
      Loop.background _ _ i (Or.inr l),if_neg (by unfold Subtract.ray;unfold port at a;omega)]

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold
