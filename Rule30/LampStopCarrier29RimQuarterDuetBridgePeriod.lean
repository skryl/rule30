import Rule30.LampStopCarrier29RimQuarterDuetBridgeTap

/-! Finite recurrence during an unknown delay. This variant of
Register.Returns.widen only assumes the pending clock up to the true
arrival. The source may change immediately after the endpoint. -/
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
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge
namespace Period
open Tap (Working)

/-- Two rows agree on rays n through n+m−1. -/
def Same (x y : Row) (n m : Nat) :=
  ∀i<m,x (-↑(n+i:Nat))=y (-↑(n+i:Nat))

/-- During a delay the working register and m extra rays recur every p ticks. -/
def Recurs (x : Row) (n r m p : Nat) :=
  ∀t,p+t≤464*r → Same (frame x (p+t)) (frame x t) n (11+m)

def roundsAt (m k : Nat) := 2*(2^m*k)
def stretch (t : Nat) := (List.range t).map fun i => beat (89+i)

variable {x y : Row} {n r m p t : Nat} {b : Bool} {v : Trace}

theorem atLeast (a : Working x n r b) (h : t≤464*r) :
    Shows x n (stretch t) := by
  intro i l
  have z := a.pause i (by simp [stretch,periods] at l ⊢;omega)
  simp only [stretch,periods,List.getElem_map,List.getElem_range] at z ⊢
  exact z

theorem base (a : Working x n r b) : Recurs x n r 0 928 := by
  intro u h i l
  have v := Tap.ahead (j:=1) a (by omega)
  have f := Data.run v.data (atLeast (t:=u) v (by omega))
  have g := Data.run a.data (atLeast (t:=u) a (by omega))
  rw [show (stretch u).length=u by simp [stretch]] at f g
  rw [Ruler.add]
  exact (f _ l).trans (g _ l).symm

theorem Recurs.widen (a : Recurs x n r m p) : Recurs x n r (m+1) (p*2) := by
  intro t l i h
  by_cases e : i<11+m
  · rw [Nat.mul_two,Nat.add_assoc,a _ (by omega) i e,a _ (by omega) i e]
  let z : Int := -↑(n+i:Nat)
  have g (u : Nat) (q : p+u≤464*r) :
      (frame x (p+u) z ^^ frame x u z)=(frame x p z ^^ x z) := by
    induction u with
    | zero => rw [Ruler.origin,Nat.add_zero]
    | succ u ih =>
      rw [←Nat.add_assoc,Three.drift,Three.drift x u,
        show z+1= -↑(n+(i-1):Nat) by unfold z;omega,
        show z+2= -↑(n+(i-2):Nat) by unfold z;omega,
        a u (by omega) (i-1) (by omega),a u (by omega) (i-2) (by omega)]
      exact (show ∀a b c : Bool,((a ^^ c) ^^ (b ^^ c))=(a ^^ b) by decide)
        _ _ _ |>.trans (ih (by omega))
  have d := (g (p+t) (by omega)).trans (g t (by omega)).symm
  rw [Nat.mul_two,Nat.add_assoc]
  exact (show ∀a b c : Bool,(a ^^ b)=(b ^^ c) → a=c by decide) _ _ _ d

theorem Recurs.multiple (a : Recurs x n r m p) (k : Nat) :
    Recurs x n r m (p*k) := by
  induction k with
  | zero =>
    intro t l i h
    rw [Nat.mul_zero,Nat.zero_add]
  | succ k ih =>
    intro t l i h
    rw [Nat.mul_succ] at l
    rw [Nat.mul_succ,Nat.add_assoc,ih _ (by omega) i h,a _ (by omega) i h]

theorem strip (a : Working x n r b) (m : Nat) :
    Recurs x n r m (928*2^m) := by
  induction m with
  | zero => simpa using base a
  | succ m ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc]
    exact ih.widen

theorem Same.step (s : Same x y n m) (a : trit x n 0=trit y n 0) :
    Same (frame x 1) (frame y 1) n m := by
  intro i hi
  rw [Three.drift x 0,Three.drift y 0,Ruler.origin,Ruler.origin,s i hi]
  rw [Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,Ruler.origin,Ruler.origin] at a
  have c : ∀p q u w : Bool,Growth.triple p q=Growth.triple u w →
      (q || p)=(w || u) ∧ q=w := by decide
  obtain ⟨q,z⟩ := c _ _ _ _ a
  cases i with
  | zero =>
    rw [show -↑(n+0:Nat)+1=(1-↑n:Int) by omega,
      show -↑(n+0:Nat)+2=(2-↑n:Int) by omega,q]
  | succ i =>
    cases i with
    | zero =>
      rw [show -↑(n+1:Nat)+1=(-↑(n+0:Nat):Int) by omega,
        show -↑(n+1:Nat)+2=(1-↑n:Int) by omega,s _ (by omega),z]
    | succ i =>
      rw [show -↑(n+(i+2):Nat)+1=(-↑(n+(i+1):Nat):Int) by omega,
        show -↑(n+(i+2):Nat)+2=(-↑(n+i:Nat):Int) by omega,
        s (i+1) (by omega),s i (by omega)]

theorem Same.run (s : Same x y n m) (a : Shows x n v) (g : Shows y n v) :
    Same (frame x v.length) (frame y v.length) n m := by
  induction v generalizing x y with
  | nil => rw [List.length_nil,Ruler.origin,Ruler.origin];exact s
  | cons q v ih =>
    have f {z : Row} (h : Shows z n (q::v)) : Shows (frame z 1) n v := by
      intro i l
      have r := h (i+1) (by simp;omega)
      rw [List.getElem_cons_succ] at r
      rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add,Nat.add_comm]
      exact r
    rw [List.length_cons,Nat.add_comm,Ruler.add,Ruler.add]
    exact ih (s.step ((a 0 (by simp)).trans (g 0 (by simp)).symm)) (f a) (f g)

theorem returns (a : Working x n r b) (m k : Nat) (h : roundsAt m k≤r) :
    let z := frame x (464*roundsAt m k)
    Working z n (r-roundsAt m k) b ∧ Same (frame z 8) (frame x 8) (n+11) m := by
  have f := Tap.ahead (j:=2^m*k) a h
  have g := (strip a m).multiple k
  rw [show 928*2^m*k=464*roundsAt m k by
    rw [roundsAt,←Nat.mul_assoc,Nat.mul_assoc 928]] at g
  have u := g 0 (by omega)
  rw [Nat.add_zero,Ruler.origin] at u
  have q : Same (frame x (464*roundsAt m k)) x (n+11) m := by
    intro i l
    rw [Nat.add_assoc]
    exact u _ (by omega)
  have w {y : Row} {s : Nat} (e : Working y n s b) :
      Shows y (n+11) (Sensor.common false) :=
    (Sensor.reads (q:=false) (by intro g;contradiction) e.data (Tap.front e)).1
  exact ⟨f,q.run (w f) (w a)⟩

end Period
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
