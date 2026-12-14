import Rule30.WatchHeadEquityRelay

/-!
An arbitrary initial difference gives that many consecutive choices
of V. The next choice increments U, leaving V intact. After the gain
there are exactly one or two fresh choices of V before the next
equality, so both amounts and the set of visited stations are unbounded.
-/
namespace Rule30.HeadEquity
open Ruler (frame add)
open Quad.Glider
open HeadRates (shift)

variable {x : Row} {n : Nat} {p : Tape} {s : State}

theorem Engine.update (h : Engine x n p s) (r : Nat) (g : radius n s≤r) :
    let a := decode x r
    let t := a.cost
    let y := Rule30.run x t
    let b := decode y (r+t)
    let z := Rule30.run x 2 (edge a.r+↑a.time-1)
    z=decide (a.u=a.v) ∧
    b=a.next p ∧
    (if z then b.u=a.u+gain (p a.r) ∧ b.v=a.v ∧ b.r=a.r+1
     else b.u=a.u ∧ b.v=a.v+1 ∧ b.r=a.r) ∧
    Rule30.run y 2 (edge b.r+↑b.time-1)=decide (b.u=b.v) := by
  have u : radius n (s.next p)≤r+s.cost := by
    unfold radius at *
    rw [State.clock]
    omega
  dsimp only
  rw [h.parsed _ g,h.step.parsed _ u,h.test,h.step.test]
  refine ⟨rfl,rfl,?_,rfl⟩
  by_cases e : s.u=s.v
  · rw [State.zero,if_pos (decide_eq_true e)]
    obtain ⟨a,b,c,_⟩ := State.equal p e
    exact ⟨a,b,c⟩
  rw [State.zero,if_neg (by simpa using e)]
  obtain ⟨a,b,c,_⟩ := h.valid.positive p e
  exact ⟨a,b,c⟩

theorem countdown (s : State) (p : Tape) (k : Nat) (e : k≤s.gap) :
    s.visit p k=⟨s.u,s.v+k,s.r⟩ ∧ s.elapsed p k=46*k := by
  induction k with
  | zero => simp [State.visit,State.elapsed]
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have g : s.u≠s.v+k := by unfold State.gap at e;omega
    rw [State.visit,State.elapsed,b,a]
    simp [State.next,State.cost,g,Nat.mul_succ,Nat.add_assoc]

theorem Engine.equality (h : Engine x n p s) :
    Engine (Rule30.run x (46*s.gap)) n p ⟨s.u,s.u,s.r⟩ := by
  have a := h.run s.gap
  have z := h.valid.order
  obtain ⟨m,d⟩ := countdown s p s.gap (Nat.le_refl _)
  rwa [m,d,show s.v+s.gap=s.u by unfold State.gap;omega] at a

theorem Engine.cycle (h : Engine x n p s) (e : s.u=s.v) :
    let d := gain (p s.r)
    Engine (Rule30.run x (3818+46*d)) n p ⟨s.u+d,s.u+d,s.r+1⟩ := by
  have a := h.step.equality
  obtain ⟨u,_,r,g,_⟩ := State.equal p e
  rwa [g,u,r,State.cost,if_pos e,←run_add] at a

theorem Engine.unbounded (h : Engine x n p s) (k : Nat) :
    ∃ t u, 3864*k≤t ∧ s.u+k≤u ∧
      Engine (Rule30.run x t) n p ⟨u,u,s.r+k⟩ := by
  induction k with
  | zero => exact ⟨_,_,by omega,Nat.le_refl _,h.equality⟩
  | succ k ih =>
    obtain ⟨t,u,a,b,c⟩ := ih
    have d := c.cycle rfl
    dsimp only at d
    rw [←run_add] at d
    have l : 1≤gain (p (s.r+k)) := by unfold gain;omega
    exact ⟨_,_,by omega,by omega,d⟩

theorem Engine.last (h : Engine x n p s) (e : s.gap=1) (m : p s.r=(false,true)) :
    let j := edge s.r
    let v := shift x s.time
    let y := fork (Rule30.run x 46) (s.next p) 1035 (j-1380) true
    let k := edge (s.r+1)+↑s.time+3909
    v (j-1380)=true ∧
    frame v 1081 (j-1380)=false ∧
    frame v 1148 (j-1412)=false ∧
    Rule30.run x 3912 k=true ∧ Rule30.run y 48 k=false := by
  have z : Tally.Pending (shift x s.time) (edge s.r) (0+1) (cards p s.r) := by
    rw [show 0+1=s.gap from e.symm]
    exact h.low
  have a : cards p s.r 0=.probe false true := by rw [(first p s.r).1,m]
  have g := ((z.visit a (i:=0) (by decide)).original).2
  rw [Nat.mul_zero,Ruler.origin] at g
  obtain ⟨_,b,c,_⟩ := z.last a
  rw [Nat.mul_zero,Nat.zero_add] at b c
  rw [←add] at c
  have f : s.u≠s.v := by unfold State.gap at e;omega
  obtain ⟨u,v,r,_⟩ := h.valid.positive p f
  have eq : (s.next p).u=(s.next p).v := by unfold State.gap at e;omega
  have k := h.step.different eq (by rw [r,m])
  dsimp only at k ⊢
  rw [r,State.clock,State.cost,if_neg f,←run_add,
    show edge (s.r+1)+↑(s.time+46:Nat)+3863=edge (s.r+1)+↑s.time+3909 by omega] at k
  exact ⟨g,b,c,k⟩

end Rule30.HeadEquity
