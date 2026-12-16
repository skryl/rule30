import Rule30.TrackStackStep

namespace Rule30.TrackStack
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackCable (Count Line Regular divide atSite)

variable {u v : Word} {p q : Bits}

theorem blind (h : u≠[]) (g : v≠[]) (x : Channel u p) (y : Channel v q)
    (a : Nat) (w : 0<a) : p a=q a := by
  obtain ⟨m,e⟩ := odd _ w
  rw [e,fold h x,fold g y]

/-- A polarity of the regular paperfolding sequence. The input
enters via the relative placement of the physical startup signal. -/
theorem paperfolding (h : u≠[]) (x : Channel u p) (a : Nat) :
    p (4*a+1)=false ∧ p (4*a+3)=true ∧ p (2*(a+1))=p (a+1) := by
  have y := fold h x 0 (2*a)
  have z := fold h x 0 (2*a+1)
  rw [show 2^0*(2*(2*a)+1)=4*a+1 by omega,decide_eq_false (by omega)] at y
  rw [show 2^0*(2*(2*a+1)+1)=4*a+3 by omega,decide_eq_true (by omega)] at z
  refine ⟨y,z,?_⟩
  obtain ⟨m,e⟩ := odd (a+1) (by omega)
  rw [e,←Nat.mul_assoc,Nat.mul_comm 2,←Nat.pow_succ,fold h x,fold h x]

variable {P : CTS.Program} {s t : Nat} {r f : UnitState P}

/-- Consuming an item turns its place into a permanent divider.
Only a nonempty appendant allocates additional places. -/
theorem used (x : Cycle p s r t f) (k : Nat) :
    ∃b c,TrackNext.Pop (wrap p) r.line s b c ∧
      k+1+f.slots=k+r.slots+(if b then P.rules r.phase else []).length := by
  obtain ⟨l,_,b,c,g,_,_,y⟩ := x
  exact ⟨b,c,g,by omega⟩

end Rule30.TrackStack
