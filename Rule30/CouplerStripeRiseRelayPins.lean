import Rule30.CouplerStripeRiseRelaySetup

/-! Two independent literal input pins lie immediately east
of the target. Every row farther west remains arbitrary. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def offset (m : Nat) (b : Bool) := if b then Rise.pulse m else 0

def reference (m e : Nat) (u : Bool) := right seed (offset m u+e)

structure Pins (x : Row) (i : Int) (e : Nat) (u z : Bool) : Prop where
  head : Shared (i+1) x (right seed e)
  first : x i=u
  second : x (i-1)=z

variable {m n e : Nat} {i j : Int} {x : Row} {u z : Bool}

theorem Setup.period (h : Setup m i e) :
    Cycle seed (i-1) (Rise.pulse m*2) := by
  obtain ⟨j,g,w⟩ := h.gap.later
  rw [Nat.mul_two,←Rise.twice]
  exact fun a l => eastern g a (by omega)

theorem Setup.ref (h : Setup m i e) (b : Bool) :
    Shared (i+1) (reference m e b) (right seed e) ∧
    reference m e b i=b ∧ reference m e b (i-1)=b := by
  have g := h.rank.depth
  have y := low h.phase (i:=i) (by omega)
  cases b with
  | false =>
    rw [reference,offset,if_neg (by decide),Nat.zero_add]
    exact ⟨fun _ _ => rfl,y,low h.phase (by omega)⟩
  | true =>
    rw [reference,offset,if_pos rfl]
    exact ⟨(eastern h.rank).later e,by rw [opposite h.rank,y];rfl,h.high⟩

theorem Pins.share (p : Pins x i e u z) (h : Setup m i e) :
    Shared i x (reference m e u) := by
  obtain ⟨g,f,_⟩ := h.ref u
  intro j l
  by_cases d : j=i
  · rw [d,p.first,f]
  exact (p.head j (by omega)).trans (g j (by omega)).symm

theorem Pins.transfer (p : Pins x i e u z) (h : Setup m i e) (t : Nat) :
    (right x t (i-1) ^^ right (reference m e u) t (i-1))=(z ^^ u) := by
  have d : Shared (i-1+1) x (reference m e u) := by rw [Int.sub_add_cancel];exact p.share h
  rw [Switch.Register.flip d,p.second,(h.ref u).2.2]

theorem Pins.diff (p : Pins x i e u z) (h : Setup m i e) (l : z≠u) :
    Diff x (reference m e u) (i-1) :=
  ⟨by rw [Int.sub_add_cancel];exact p.share h,by rwa [p.second,(h.ref u).2.2]⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay
