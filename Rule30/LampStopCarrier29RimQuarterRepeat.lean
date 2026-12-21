import Rule30.LampStopCarrier29RimQuarterConsume

/-! A common moving-frame period for a finite strip under the 35-site east
background. The period bound is exponential, without a speedup claim. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Register
open Carrier29 (east)

/-- East of a chosen site the period refers to the right-moving frame. -/
def Returns (x : Row) (j : Int) (P : Nat) :=
  ∀t : Nat,∀i≥j,frame x (P+t) i=frame x t i

variable {x : Row} {j : Int} {P : Nat}

theorem Returns.more (h : Returns x j P) (m : Nat) :
    Returns x j (m*P) := by
  induction m with
  | zero => simp [Returns]
  | succ m ih =>
    intro t i l
    rw [Nat.succ_mul,Nat.add_assoc,ih _ i l,h t i l]

theorem Returns.widen (h : Returns x j P) : Returns x (j-1) (P*2) := by
  intro t i l
  have g (u : Nat) : (frame x (P+u) i ^^ frame x u i)=(frame x P i ^^ x i) := by
    induction u with
    | zero => rw [Ruler.origin,Nat.add_zero]
    | succ u ih =>
      rw [←Nat.add_assoc,Three.drift,Three.drift x u,h u (i+1) (by omega),h u (i+2) (by omega)]
      exact (show ∀a b c : Bool,((a ^^ c) ^^ (b ^^ c))=(a ^^ b) by decide) _ _ _ |>.trans ih
  have a := (g (P+t)).trans (g t).symm
  rw [Nat.mul_two,Nat.add_assoc]
  exact (show ∀a b c : Bool,(a ^^ b)=(b ^^ c) → a=c by decide) _ _ _ a

theorem Returns.strip (h : Returns x j P) (n : Nat) :
    Returns x (j-↑n) (P*2^n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [show (j-↑(n+1:Nat))=j-↑n-1 by omega,Nat.pow_succ,←Nat.mul_assoc]
    exact ih.widen

theorem Returns.later (h : Returns x j P) (m : Nat) :
    Returns (frame x m) j P := by
  intro t i l
  rw [←Ruler.add,←Ruler.add,show m+(P+t)=P+(m+t) by omega,h _ i l]

theorem eastStep (t i : Nat) :
    east (t+1) i=(east t i ^^ (east t (i+1) || east t (i+2))) := by
  have h : ∀u : Fin 29,∀j : Fin 35,
      east (u.val+1) j.val=(east u.val j.val ^^ (east u.val (j.val+1) || east u.val (j.val+2))) := by
    decide +kernel
  have a := h ⟨t%29,by omega⟩ ⟨i%35,by omega⟩
  simp only [east,Nat.mod_mod,show (t%29+1)%29=(t+1)%29 by omega,
    show (i%35+1)%35=(i+1)%35 by omega,show (i%35+2)%35=(i+2)%35 by omega] at a
  exact a

theorem eastReturns (v : List Bool) (s : RingScan.Tape) :
    Returns (Rearm.arm v s) 19 29 := by
  have a (t : Nat) (i : Int) (l : 19≤i) :
      frame (Rearm.arm v s) t i=east t (i+1).toNat := by
    induction t generalizing i with
    | zero =>
      rw [Ruler.origin,Rearm.arm,if_neg (by omega),Carrier29.board,if_pos (by omega),
        Carrier29.tip,if_neg (by omega)]
    | succ t ih =>
      rw [Three.drift,ih _ l,ih _ (by omega),ih _ (by omega),eastStep,
        show (i+1+1).toNat=(i+1).toNat+1 by omega,show (i+2+1).toNat=(i+1).toNat+2 by omega]
  intro t i l
  rw [a _ _ l,a _ _ l,east,east,show (29+t)%29=t%29 by omega]

end Adjust.Quarter.Register
end Rule30.LampStop.Carrier29.Rim
