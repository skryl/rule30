import Rule30.QuickJumpMux

/-!
Run the eight-tick processor for 36 ticks from phase four and then
the ten-tick processor forever. The first NAND report and its 24-tick
feedback cycle lie in the region of exact agreement with the original
eight-tick controller.
-/
namespace Rule30.Quick.Seven.Jump
open Return (Safe half resume)
open Dispatch
open Decade (Rail packed)

def introClock : Decade.Schedule := fun j => (Quick.clock (4+j),false)
def cap := Decade.rewind (Decade.ground 0) introClock 0 36
def start (x : Nat) := packed cap x
def rest (x : Nat) := Decade.word x introClock 36
def pattern (t : Nat) := if t<36 then decide (t%8≠3) else decide ((t-36)%10≠9)

variable {x : Nat}

theorem model (x t : Nat) : Decade.word x introClock t=half x t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Decade.word,ih];rfl

theorem accepts (h : Safe x) : Decade.Accepts x introClock 36 := by
  intro j hj
  rw [model]
  by_cases p : (4+j)%8=7
  · have v := Feed.Relay.safe_edge h j p
    rw [Feed.Relay.drive h,edge] at v
    unfold Decade.Matches
    rw [v]
    rfl
  simp [Decade.Matches,introClock,Quick.clock,p]

theorem terminal (h : Safe x) :
    run (start x) 36=Decade.row (rest x) ∧ Ready (rest x) := by
  refine ⟨(accepts h).final _,?_⟩
  have z : rest x=Quick.word (resume x) 4 := by
    rw [rest,model]
    have p := Feed.Relay.drive h 36
    rw [show 36=4+8*4 by decide,run_add,h.entry.1,h.2.round] at p
    apply Nat.eq_of_testBit_eq
    intro i
    have e := congrFun p (1+↑i)
    rw [row,right,right] at e
    exact e.symm
  rw [z]
  exact h.2.stable _

theorem timing (h : Safe x) (t : Nat) : run (start x) t 0=pattern t := by
  rw [pattern]
  split
  · next l =>
      exact ((accepts h).pin _ _ l).trans (by
        simp [introClock,Quick.clock,show (4+t)%8=7 ↔ t%8=3 by omega])
  rw [show t=36+(t-36) by omega,run_add,(terminal h).1,Decade.timing (terminal h).2]
  simp;omega

private theorem physical (h : Safe x) (t : Nat) (l : t≤36) (i : Int) (a : 0≤i) :
    run (start x) t i=run (Return.start x) t i := by
  by_cases e : i=0
  · subst i
    rw [timing h,pattern,Feed.Relay.drive h,center,Quick.clock]
    by_cases p : t<36
    · simp [p,show (4+t)%8=7 ↔ t%8=3 by omega]
    rw [show t=36 by omega]
    rfl
  change run (Decade.start _ introClock 36 x) t i=_
  rw [(accepts h).run _ _ l,model,Feed.Relay.drive h,packed,state,if_neg (by omega),if_neg (by omega)]

theorem low (h : Safe x) (t : Nat) (p : run (start x) t 0=false) :
    run (start x) t 1=false := by
  by_cases e : t<36
  · rw [timing h,pattern,if_pos e] at p
    have q : t%8=3 := by simp at p;exact p
    rw [physical h t (by omega) 1 (by omega)]
    exact Feed.Relay.safe_edge h _ (by omega)
  rw [show t=36+(t-36) by omega,run_add,(terminal h).1] at p ⊢
  exact Decade.low (terminal h).2 _ p

private theorem predecessor (y : Row) (t : Nat) (i : Int) :
    run y t i=(run y (t+1) (i+1) ^^ (run y t (i+1)||run y t (i+2))) := by
  rw [run,step,show i+1-1=i by omega,show i+1+1=i+2 by omega]
  simp [localRule]

theorem window (h : Safe x) (k t : Nat) (l : k+t≤36) (i : Int) (a : -↑k≤i) :
    run (start x) t i=run (Return.start x) t i := by
  induction k generalizing t i with
  | zero => exact physical h t (by omega) i (by omega)
  | succ k ih =>
    rw [predecessor,predecessor (Return.start x) t i,
      ih (t+1) (by omega) _ (by omega),ih t (by omega) _ (by omega),
      ih t (by omega) _ (by omega)]

theorem ongoing (h : Safe x) (k : Nat) :
    let t := 36+10*(k+1)
    let r := nand (run (start x) (t+1) 3) (run (start x) (t+1) 4)
    run (start x) (t+7) 2=r ∧ run (start x) (t+8) 1=(!r) ∧ run (start x) (t+8) 2=r := by
  dsimp only
  simp only [Nat.add_assoc,run_add,(terminal h).1]
  simpa only [run_add] using Decade.live (terminal h).2 k

end Rule30.Quick.Seven.Jump
