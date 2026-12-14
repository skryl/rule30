import Rule30.WatchHeadEquityMove

/-!
Two hidden records identify the origin and the first station.
Every transition returns their entire half-line exactly in ray
coordinates. The low waiting bank contains the unused program.
-/
namespace Rule30.HeadEquity
open Quad.Hidden (bank)
open Ruler (frame add same)
open HeadRates (shift)

def marks (n : Nat) : Row := fun i => decide (i=0 ∨ i=↑n+3)

def High (x : Row) (n : Nat) := ∀ j≥0,x j=bank (marks n) j

structure Engine (x : Row) (n : Nat) (p : Tape) (s : State) : Prop where
  valid : s.Valid n
  high : High (shift x s.time) n
  low : Low (shift x s.time) s p

variable {x : Row} {n : Nat} {p : Tape} {s : State}

theorem High.returned (h : High x n) (t : Nat) (e : t%46=0) :
    High (frame x t) n := by
  have w : frame (bank (marks n)) t=bank (marks n) := by
    rw [show t=46*(t/46) by omega,Quad.Hidden.repeats]
  intro j hj
  exact (same h _ _ hj).trans (congrFun w j)

private theorem move (v : Row) (k : Int) (t : Nat) :
    run (shift v k) t=shift (run v t) k := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,run,ih]
    funext i
    simp only [step,shift]
    congr 2 <;> omega

theorem cross (v : Row) (k : Int) (t : Nat) :
    frame (shift v k) t=shift (run v t) (k+↑t) := by
  funext i
  rw [frame,move,shift,shift,show i+↑t+k=i+(k+↑t) by omega]

theorem Engine.step (h : Engine x n p s) :
    Engine (run x s.cost) n p (s.next p) := by
  have a := h.high.returned s.cost (by unfold State.cost;split <;> decide)
  have b := h.low.advance h.valid
  rw [cross,←Int.natCast_add,←State.clock p] at a b
  exact ⟨h.valid.advance p,a,b⟩

theorem Engine.run (h : Engine x n p s) (k : Nat) :
    Engine (Rule30.run x (s.elapsed p k)) n p (s.visit p k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [State.elapsed,run_add,State.visit]
    exact ih.step

theorem Engine.test (h : Engine x n p s) :
    Rule30.run x 2 (edge s.r+↑s.time-1)=s.zero := by
  have a := (h.low.test h.valid).1
  rwa [cross,shift,show edge s.r-3+(↑s.time+↑(2:Nat))=edge s.r+↑s.time-1 by omega] at a

theorem Engine.nextTest (h : Engine x n p s) :
    let u := s.next p
    Rule30.run x (s.cost+2) (edge u.r+↑u.time-1) =
      if s.u=s.v then false else s.gap==1 := by
  dsimp only
  rw [run_add,h.step.test]
  by_cases e : s.u=s.v
  · rw [if_pos e,(State.equal p e).2.2.2.2]
  rw [if_neg e,(h.valid.positive p e).2.2.2.2]

theorem Engine.two (h : Engine x n p s) (e : s.u=s.v) :
    let a := s.next p
    let b := a.next p
    a.u=s.u+gain (p s.r) ∧ a.v=s.v ∧ a.zero=false ∧
    b.u=a.u ∧ b.v=a.v+1 ∧ b.r=a.r ∧ b.zero=(gain (p s.r)==1) := by
  obtain ⟨u,v,_,d,g⟩ := State.equal p e
  have a : (s.next p).u≠(s.next p).v := by
    rw [State.zero,decide_eq_false_iff_not] at g
    exact g
  obtain ⟨i,j,k,_,q⟩ := h.step.valid.positive p a
  rw [d] at q
  exact ⟨u,v,g,i,j,k,q⟩

end Rule30.HeadEquity
