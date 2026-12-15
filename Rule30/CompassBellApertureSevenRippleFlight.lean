import Rule30.CompassBellApertureSevenRippleFace

namespace Rule30.Watched.Control.Seven.Edge.Ripple
open Twist (Command Lane Front remaining lower endSite command combined)
open Torch (Outside pull mix)

variable {s x y : Row} {r n : Nat} {cs : List Command} {b : Bool} {l m : Int}

theorem meet (u : Lane x n m)
    (z : ∀ d<n,Outside (run y d) d 1 (m-1)) {i : Nat} (p : i≤n) :
    run (mix 0 x y) i=mix i (run x i) (run y i) := by
  induction i with
  | zero => rfl
  | succ d ih =>
    rw [run,ih (by omega),run,run]
    exact Twist.adjacent (m:=m-1) (fun i h => u d (by omega) i (by omega)) (z d (by omega))

theorem coexist (u : Lane x 252 m) (w : 1≤m)
    (z : ∀ d<252,Outside (run y d) d 1 (m-1)) :
    Gap (mix 0 x y) 252 (mix 0 (run x 252) (run y 252)) := by
  constructor
  · rw [meet u z (Nat.le_refl _)]
    funext i
    rw [mix,mix,wall,wall,show 252%7=0 by decide]
  intro d p
  have f : ¬alarm.fires (wall d) := fun t => silent ⟨d,by rw [ether];exact t⟩
  rw [Watched.alarm_iff] at f ⊢
  rw [meet u z (Nat.le_of_lt p),Torch.base ((z d p).lower 0 (by decide)),
    Torch.base ((z d p).lower 1 (by decide)),u _ p _ (by omega),u _ p _ w]
  exact f

theorem exchange (x y : Row) (i : Int) : flip (mix 28 x y) i=mix 0 (flip x i) y := by
  funext j
  by_cases h : j=i <;> simp [flip,mix,h,wall,show 28%7=0 by decide]

theorem pass (g : Command) (h : Front s (remaining r cs+5) b)
    (u : 1≤lower r (g::cs)) :
    ∃ z,Front z (remaining r cs) (Twist.next g b) ∧
      Gap (combined r (g::cs) s) 280 (combined r cs z) := by
  let j := remaining r cs
  have a : Lane (command g j s) 280 (endSite j) := h.during g
  have v := Twist.regular (d:=280) (Twist.finite r cs) (by decide)
  rw [Twist.less] at u
  have w : 1≤endSite j := by unfold endSite j remaining;unfold lower at u;omega
  refine ⟨_,h.nextSlot g,?_⟩
  rw [combined,Twist.packet,Twist.commute]
  exact ⟨Twist.arrival a v (by decide),Twist.avoid a v (by omega) w⟩

theorem altered (h : Front s (remaining r cs+5) b) (u : 1≤lower r (keep::cs)) :
    let j := remaining r cs
    let a := run (combined r (keep::cs) s) 28
    a (site j)=b ∧ ∃ z,Front z j (!b) ∧ Gap (flip a (site j)) 252 (combined r cs z) := by
  let j := remaining r cs
  have a : Lane (command keep j s) 280 (endSite j) := h.during keep
  have v := Twist.regular (d:=280) (Twist.finite r cs) (by decide)
  rw [Twist.less] at u
  have w : 1≤endSite j := by unfold endSite j remaining;unfold lower at u;omega
  have e := Twist.overlay (d:=28) a v (by decide)
  let y := pull 280 (endSite j) (Twist.packet r cs)
  have p : run y 28 (site j)=wall 28 (site j) :=
    (v.back.2 28 (by decide)).upper _ (by unfold site endSite j;omega)
  have k : ∀ d<252,Outside (run (run y 28) d) d 1 (endSite j-1) := by
    intro d l
    rw [←run_add]
    have m := v.back.2 (28+d) (by omega)
    have y0 : wall (28+d)=wall d := by
      funext i;rw [wall,wall,show (28+d)%7=d%7 by omega]
    constructor
    · intro i f;rw [←y0];exact m.lower _ (by omega)
    intro i f;rw [←y0];exact m.upper _ (by unfold j at *;omega)
  have g := coexist (during h) w k
  rw [←run_add,show 28+252=280 by decide] at g
  have y1 : run y 280=Twist.packet r cs := v.back.1
  rw [y1] at g
  dsimp only [combined,Twist.packet]
  rw [Twist.commute,e,Torch.base p,exchange]
  exact ⟨visible h,_,onward h,g⟩

end Rule30.Watched.Control.Seven.Edge.Ripple
