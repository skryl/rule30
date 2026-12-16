import Rule30.TrackChimeOctetWatch

/-! The stationary receiver and every eight-rule command on one
orbit. The clock proof holds for every sequence of real gate readings.
No correctness property of the channel is used to build it. -/
namespace Rule30.TrackChime.Octet
open HiddenTile.Holly.Home
open HiddenTile.Ivy.Fifo (Word)
open Trio (State)
set_option Elab.async false
set_option maxHeartbeats 1700000

variable {x : Row} {P w : Word}

theorem opposite (n : Nat) : idle (70*(n+1))=(!idle (70*n)) := by
  unfold idle
  by_cases h : n%2=1
  · rw [decide_eq_false (by omega),decide_eq_true (by omega)];rfl
  rw [decide_eq_true (by omega),decide_eq_false (by omega)];rfl

theorem boundary (n : Nat) : focus (70*n)=2 := by
  rw [focus,Trio.focus,Trio.pin,if_pos (by omega)]

def marker (s t : State) :=
  [4,1,4,1,8,1,7,1,7,1,11,1,3,1,3,1][4*s.val+t.val]!

def probe (d : Bool) (s t : State) := if d then marker t s else marker s t

theorem apart (d : Bool) (s t : State) :
    12≤Sixteen.span (encode 2 d s) ∧ 12≤Sixteen.span (encode 2 (!d) t) ∧
    probe d s t<12 ∧ (Sixteen.code (encode 2 d s)).testBit (probe d s t)≠
      (Sixteen.code (encode 2 (!d) t)).testBit (probe d s t) := by
  decide +revert +kernel

theorem active (g : Armed x) : Cycle.Active x 73400320 := by
  refine ⟨by decide,?_,?_⟩
  · intro i h
    have f := (visit g 70).base i h
    rw [show control 70=control 0 from periodic 0] at f
    exact f.trans (g.base i h).symm
  intro n
  have f := (visit g (70*n)).word
  have u := (visit g (70*(n+1))).word
  rw [boundary,←Nat.mul_assoc] at f
  rw [boundary,←Nat.mul_assoc,opposite,Nat.mul_succ] at u
  let j := probe (idle (70*n)) (reg x (70*n)) (reg x (70*(n+1)))
  obtain ⟨b,c,r,l⟩ := apart (idle (70*n)) (reg x (70*n)) (reg x (70*(n+1)))
  change j<12 at r
  refine ⟨↑j,by omega,by omega,?_⟩
  have k := f j (by omega)
  have m := u j (by omega)
  rw [Int.zero_add] at k m
  exact fun e => l (k.trans (e.trans m.symm))

def board (P w : Word) : Cycle.Board P w where
  x := install (TrackUniform.row P w)
  R := 73400320
  d := 38
  pulse := active (ready _)
  short := Nat.le_trans (by decide) (Cycle.large ..)
  width := by decide
  data := free _

theorem liveBoard (P w : Word) : Armed (board P w).x := ready _

end Rule30.TrackChime.Octet
