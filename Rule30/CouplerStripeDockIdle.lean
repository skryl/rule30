import Rule30.CouplerStripeSpliceObserve

/-! An idle copy of the receiver. In the eastgoing frame the
two steering cells simply alternate. Every fixed number of cells
immediately west of them is eventually available again, exactly. -/
namespace Rule30.WriteChain.Dock
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def idle (r : Bits) (m : Nat) : Row := fun j =>
  let P : Int := pin m
  if j<P then seed (arm m false []) j
  else if j=P then (r.1 ^^ r.2)
  else if j=P+1 then r.2 else false

def blank (x : Row) (m : Nat) := Tail x Stripe.blank (↑(pin m)+2)

theorem vacant (r : Bits) (m : Nat) : blank (idle r m) m := by
  intro j l
  unfold idle
  dsimp only
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  rfl

theorem blank.later {x : Row} {m : Nat} (h : blank x m) (t : Nat) :
    blank (ray x t) m := by
  induction t with
  | zero => rw [Stripe.atZero];exact h
  | succ t ih =>
    intro i l
    rw [Stripe.onRay,ih i l,ih _ (by omega),ih _ (by omega)]
    rfl

def old (r : Bits) := r.1 ^^ r.2

theorem ports (r : Bits) (m t : Nat) :
    (ray (idle r m) t (pin m),ray (idle r m) t (↑(pin m)+1))=drive r (14+t) := by
  induction t with
  | zero =>
    rw [Stripe.atZero,drive,if_neg (by decide),if_pos (by decide)]
    simp only [idle,Int.lt_irrefl,↓reduceIte,Int.not_lt.mpr (show (↑(pin m):Int)≤↑(pin m)+1 by omega),
      show (↑(pin m):Int)+1≠↑(pin m) by omega]
  | succ t ih =>
    have e := (vacant r m).later t
    rw [drive,if_neg (by omega)] at ih ⊢
    rw [Stripe.onRay _ t (pin m),Stripe.onRay _ t (↑(pin m)+1),
      e (↑(pin m)+2) (by omega),e (↑(pin m)+1+1) (by omega),e (↑(pin m)+1+2) (by omega)]
    by_cases l : (14+t)%2=0
    · rw [if_pos l] at ih
      rw [if_neg (by omega)]
      rw [Prod.mk.inj ih |>.1,Prod.mk.inj ih |>.2]
      simp [Stripe.blank,localRule]
    rw [if_neg l] at ih
    rw [if_pos (by omega)]
    rw [Prod.mk.inj ih |>.1,Prod.mk.inj ih |>.2]
    simp [Stripe.blank,localRule]

def Period (r : Bits) (m N : Nat) :=
  0<N ∧ Tail (ray (idle r m) (6*N)) (idle r m) (-1)

def spacing (m : Nat) := 2^(pin m+2)

theorem sufficient (r : Bits) (m : Nat) : Period r m (spacing m) := by
  have v : Tail (idle r m) Stripe.blank (-1+↑(pin m+3:Nat)) := by
    rw [show (-1:Int)+↑(pin m+3:Nat)=↑(pin m)+2 by omega]
    exact vacant _ _
  refine ⟨Nat.pow_pos (by decide),?_⟩
  rw [show 6*spacing m=2^(pin m+3)*3 by
    unfold spacing;rw [Nat.pow_succ 2 (pin m+2)];omega]
  exact Stripe.finiteRay v 3

def shift (N q : Nat) := (6*N)*q
def turn (N q : Nat) := 14+shift N q

theorem Period.repeats {r : Bits} {m N : Nat} (h : Period r m N) (q : Nat) :
    Tail (ray (idle r m) (shift N q)) (idle r m) (-1) := by
  induction q with
  | zero => rw [shift,Nat.mul_zero,Stripe.atZero];exact fun _ _ => rfl
  | succ q ih =>
    rw [shift,Nat.mul_succ,Stripe.rayAdd]
    exact fun i l => (Stripe.rayTail ih _ i l).trans (h.2 i l)

end Rule30.WriteChain.Dock
