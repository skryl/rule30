import Rule30.WatchHeadEquityForced

/-!
The gain card controls the next difference. Its two possible starting
phases leave one or two waits at the next station. The flag intervention
also advances the station, with the remaining program intact.
-/
namespace Rule30.HeadEquity
open Ruler (frame add same)
open Quad.Glider
open Quad.Glider.Tally (Machine Pending Stream answer rest)
open HeadRates (shift)

def finish (q : Bool) := 1886-23*q.toNat

variable {x : Row} {j : Int} {n r : Nat} {u v q : Bool} {w : Stream}
variable {p : Tape} {s : State}

theorem advance (h : Machine x (edge r-2524) q (rest (cards p r) 1)) :
    Pending (frame x (finish q)) (edge (r+1)) (1+q.toNat) (cards p (r+1)) := by
  have a := h.step
  have g : rest (cards p r) 1 0=.gain := (first p r).2
  have b := h.bank.tail
  rw [g] at a
  rw [Tally.rest_add,show 1+1=2 by decide,later,
    show edge r-2524-2524=edge (r+1) by unfold edge;omega] at a b
  exact remaining a b (Tally.phase_zero _) (by cases q <;> decide) (by cases q <;> decide)

theorem bypass (h : Pending x (edge r) (n+1) (cards p r)) :
    let y := Tally.redirect x (edge r)
    PairWrite (frame y 18) (edge r) true ∧
    Pending (frame y 3816) (edge (r+1)) (gain (p r)) (cards p (r+1)) := by
  obtain ⟨_,_,_,_,a⟩ := h.redirect (first p r).1
  have g := advance a
  rw [←add] at g
  have t (q : Bool) : 1930+23*q.toNat+finish q=3816 := by cases q <;> rfl
  rw [t] at g
  exact ⟨redirectedPair h (first p r).1,g⟩

def turn (s : State) (p : Tape) := State.mk (s.v+gain (p s.r)) s.v (s.r+1)

def edited (x : Row) (s : State) :=
  Courier.set (run x 2) (edge s.r+↑s.time-1) true

theorem turnReady (h : s.Valid n) (p : Tape) :
    (turn s p).Valid n ∧ (turn s p).time=s.time+3818 ∧
    (turn s p).gap=gain (p s.r) := by
  have a := h.index
  simp only [turn,State.time,State.gap]
  refine ⟨⟨by simp,by simp;omega,Or.inl ?_⟩,by omega,by omega⟩
  unfold gain
  cases answer (p s.r).1 (p s.r).2 <;> simp [State.gap] <;> omega

theorem cut (x : Row) (s : State) :
    Tally.redirect (shift x s.time) (edge s.r)=shift (edited x s) (↑s.time+2) := by
  funext i
  rw [Tally.redirect,cross,edited]
  simp only [shift,Courier.set]
  simp only [show (↑(2:Nat):Int)=2 by rfl,show i+((s.time:Int)+2)=edge s.r+↑s.time-1 ↔
    i=edge s.r-3 by omega]

theorem Engine.bypass (h : Engine x n p s) (d : s.v<s.u) :
    let y := edited x s
    Rule30.run x 2 (edge s.r+↑s.time-1)=false ∧
    PairWrite (frame (shift y (↑s.time+2)) 18) (edge s.r) true ∧
    Engine (Rule30.run y 3816) n p (turn s p) := by
  have a : Pending (shift x s.time) (edge s.r) (s.gap-1+1) (cards p s.r) := by
    rw [show s.gap-1+1=s.gap by unfold State.gap;omega]
    exact h.low
  have z := HeadEquity.bypass a
  dsimp only at z ⊢
  rw [cut] at z
  obtain ⟨v,t,g⟩ := turnReady h.valid p
  refine ⟨by rw [h.test,State.zero,decide_eq_false (by omega)],z.1,v,?_,?_⟩
  · have e (i : Int) (hi : i≥0) :
        shift (edited x s) (↑s.time+2) i=frame (shift x s.time) 2 i := by
      rw [←cut,Tally.redirect,Courier.set,if_neg (by unfold edge;omega)]
    intro i hi
    have b := same e 3816 i hi
    rw [←add,cross,show (↑s.time:Int)+2+↑(3816:Nat)=↑(turn s p).time by omega] at b
    exact b.trans (h.high.returned _ (by decide) _ hi)
  rw [Low,t,g,Int.natCast_add,show (turn s p).r=s.r+1 from rfl]
  have f := z.2
  rw [cross,show (↑s.time:Int)+2+↑(3816:Nat)=↑s.time+↑(3818:Nat) by omega] at f
  exact f

end Rule30.HeadEquity
