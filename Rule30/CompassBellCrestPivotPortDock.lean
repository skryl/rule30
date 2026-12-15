import Rule30.CompassBellCrestPivotPortGuard

namespace Rule30.HiddenTile.Difference.Pivot.Port
open Ruler (frame)
open Restart (under realized Past)
open Turn (Pulse Command copy tone)
open Buffer (spanTime)

def port (n : Nat) := center n+68
def contact (n d : Nat) := d+69+spanTime n

def dock (a b : Bool) (n : Nat) : Row := fun i =>
  if i<center n-69 then under tone (center n) 69 (terminal a b n) i
  else (Turn.packet copy).testBit (i-(center n-69)).toNat

variable {x : Row} {n d : Nat} {a b s : Bool}

theorem docked (h : ∀ i<port n,x i=dock a b n i) :
    Final (run x 69) a b n (x (port n)) := by
  have p : Pulse x (port n) (x (port n)) copy := by
    refine ⟨?_,rfl⟩
    intro i hi
    rw [h _ (by omega),dock,if_neg (by unfold port;omega),
      show (port n-137+↑i-(center n-69)).toNat=i by unfold port;omega]
  have w := p.signal
  rw [show port n-68=center n by unfold port;omega,show copy.action (x (port n))=x (port n) by
    simp [copy,Command.action]] at w
  refine ⟨w,?_⟩
  apply realized (d:=69) (t:=0) (c:=tone)
  · intro i hi
    rw [run,h _ (by unfold port;omega),dock,if_pos (by omega)]
  intro r l
  rw [Nat.zero_add,show center n-↑(69:Nat)-↑(0:Nat)=port n-137 by unfold port;omega]
  exact p.path.1 r l

theorem advanceOutcome {u v : Nat} (h : Outcome (run x u) 0 s v)
    (e : ∀i,i<u → ¬detector.fires (run x i)) : Outcome x 0 s (u+v) := by
  simp only [Outcome,Nat.zero_add,←run_add] at h ⊢
  constructor
  · intro i _ lt
    by_cases p : i<u
    · exact e _ p
    have g := h.1 (i-u) (by omega) (by omega)
    rwa [Nat.add_sub_of_le (by omega : u≤i)] at g
  split
  next g =>
    rw [if_pos g] at h
    exact h.2
  next g =>
    rw [if_neg g] at h
    intro i l
    have q := h.2 (i-u) (by omega)
    rwa [Nat.add_sub_of_le (by omega : u≤i)] at q

theorem Final.alarm (q : Final (run x (d+69)) a b n s)
    (m : 11*(d+69)+40≤10*n) :
    Outcome x 0 (answer a b s) (contact n d+due a b s false) := by
  apply advanceOutcome (u:=contact n d)
  · have h := control q.ready (q.arrive (by omega)) false false false
    simpa only [same,Bool.xor_false,contact,run_add] using h
  intro i hi
  by_cases e : i<d+69
  · exact q.quiet m e
  have h := q.early (t:=i-(d+69)) (by unfold contact at hi;omega)
  rwa [←run_add,Nat.add_sub_of_le (by omega : d+69≤i)] at h

def extent (n d : Nat) := contact n d+3

theorem lower (a b : Bool) (n : Nat) : Past (dock a b n) (Restart.base (extent n 0)) := by
  have p : Past (terminal a b n) (Restart.base (spanTime n+3)) := by
    intro i hi
    unfold Restart.base at hi
    rw [terminal,if_pos (by unfold edge;omega),tail _ _ _ (by unfold edge;omega)]
    by_cases l : i%2=0
    · rw [decide_eq_true l,decide_eq_true (by unfold edge;omega)]
    rw [decide_eq_false l,decide_eq_false (by unfold edge;omega)]
  have q := p.underneath (j:=center n) (by unfold Restart.base center;omega) tone 69
  intro i hi
  unfold extent contact Restart.base at hi
  rw [dock,if_pos (by unfold center;omega)]
  exact q _ (by unfold Restart.base;omega)

end Rule30.HiddenTile.Difference.Pivot.Port
