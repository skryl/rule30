import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainDivide

/-!
Sample the front quotient and the one-hot residue by ordinary forward
Rule 30 cells. No inverse computation is needed for the readout.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Divide

variable {x s : Tape} {n B i j r k d a : Nat} {f : Tape → Tape}

def lag (d : Nat) := 15*phase d
def row (f : Tape → Tape) (n d k : Nat) :=
  Double.config (build f n d k (layout material)) (edge n d k)

theorem edgeAdd (n d r k : Nat) :
    edge n d (r+k)=edge n d r+span (d+1)*k := by
  rw [edge,Nat.mul_add,←Nat.add_assoc];rfl

theorem restored (x s : Tape) (n d t q : Nat) (h : q<n+130) :
    steps (Double.prepare (steps x 28) n (phase d) s) (t+lag d) q=steps x t q := by
  have e : ∀u<n+130, Double.prepare (steps x 28) n (phase d) s u=
      passes (steps x 28) (15*phase d+28) u := fun _ hu => if_pos hu
  rw [through e _ _ h,Nat.add_comm (15*phase d),passes_add,reverse_cancel,
    Nat.add_comm t,lag,steps_add,cancel]

theorem nested (f : Tape → Tape) (n d r k t q : Nat) (h : q≤edge n d r+130) (s : Tape) :
    steps (build f n d (r+k) s) (t+lag d*k) q=
      steps (build f n d r (if k=0 then s else seed (d+1))) t q := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have l : q<n+span (d+1)*(r+k+1)+130 := by
      change q<edge n d (r+k+1)+130
      rw [Nat.add_assoc,edgeAdd,Nat.mul_succ]
      have g : 0<span (d+1) := by unfold span;omega
      omega
    rw [←Nat.add_assoc,build,Nat.mul_succ (lag d),←Nat.add_assoc t,
      restored _ _ _ _ _ _ l,ih]
    simp

def tail (d b : Nat) := if b=0 then layout material else seed (d+1)

theorem sight (f : Tape → Tape) (n d r b t q : Nat) (h : q≤edge n d r+130) :
    let u := t+lag d*b
    Rule30.run (row f n d (r+b)) u
      (↑u+↑(edge n d r)+↑(span (d+1)*b : Nat)+407-↑q)=
      steps (build f n d r (tail d b)) t q := by
  have e := nested f n d r b t q h (layout material)
  dsimp only
  rw [row,Double.translate,tail,←e,←run_eq]
  dsimp only [atTime,Cascade.frame]
  rw [edgeAdd]
  congr 1 <;> omega

/-- The quotient is added to the initial front. The rear uses the
complement of the remainder. Both are still present at the reused port. -/
def countTime (B d k r : Nat) := 28+15*(count B d k+r)+lag d*d

theorem front (p : Supports f n B i (encode d k a)) (v : a≤k) (l : r≤i+a/(d+1)) :
    let t := countTime B d k r
    Rule30.run (row f n d (k+d)) t (↑t+↑(span (d+1)*d : Nat)+408)=(r != i+a/(d+1)) := by
  have g := result p v (tail d d)
  have w := g.ends.front
  have pos := g.size
  have y := sight f n d k d (28+15*(count B d k+r)) (edge n d k-1) (by omega)
  have z : edge n d k-1+1=edge n d k := by omega
  have u := forward_sample (n:=edge n d k-1) (r:=count B d k+r) (a:=count B d k+(i+a/(d+1)))
    (x:=steps (build f n d k (tail d d)) 28) (by rw [z];exact w) (by omega)
  rw [run_eq,←steps_add] at u
  dsimp only [countTime] at y ⊢
  rw [show (↑(28+15*(count B d k+r)+lag d*d : Nat):Int)+↑(edge n d k)+
      ↑(span (d+1)*d : Nat)+407-↑(edge n d k-1 : Nat)=
      ↑(28+15*(count B d k+r)+lag d*d : Nat)+↑(span (d+1)*d : Nat)+408 by omega] at y
  rw [y,u]
  by_cases h : r=i+a/(d+1)
  · simp [h]
  rw [bne_iff_ne.mpr h]
  exact bne_iff_ne.mpr (by omega)

theorem wheel (j k : Nat) (l : r≤d) :
    rear d j (k+r)=0 ↔ rear d j k=r := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    rw [show k+(r+1)=k+1+r by omega,ih _ (by omega),rear,reload]
    split <;> omega

def pinTime (d r : Nat) := 1+lag d*r
def pin (y : Row) (d r : Nat) :=
  Rule30.run y (pinTime d r) (↑(pinTime d r)+↑(span (d+1)*r : Nat)+277)

/-- For fixed divisor these input-independent local tests use times
and sites independent even of the input bound k. -/
theorem residue (p : Supports f n B i (encode d k a)) (v : a≤k) (l : r≤d) :
    pin (row f n d (k+d)) d r=true ↔ a%(d+1)=r := by
  let u := k+(d-r)
  have g := cycle p d u (tail d r)
  have e := (Double.contact (Double.runs g.ends.back g.fixed) g.supply).2.2
  have y := sight f n d u r 1 (edge n d u+130) (by omega)
  dsimp only at y
  rw [show u+r=k+d by unfold u;omega,
    show (↑(1+lag d*r : Nat):Int)+↑(edge n d u)+↑(span (d+1)*r : Nat)+407-
      ↑(edge n d u+130 : Nat)=↑(1+lag d*r : Nat)+↑(span (d+1)*r : Nat)+277 by omega] at y
  rw [pin,pinTime,y,e,beq_iff_eq]
  unfold u
  rw [wheel _ _ (by omega),(divide v d).2]
  have z := Nat.mod_lt a (show 0<d+1 by omega)
  omega

end Divide

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
