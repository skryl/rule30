import Rule30.QuickTwenty

/-!
A first NAND round writes an ordinary pair of copies. A second
round uses that register and resets the enable bit by the end of
the twenty-tick cycle, for every right word satisfying Ready.
-/
namespace Rule30.Quick.Twenty
open Decade (packed)
open Pace (Active)

def row (x : Nat) := packed (ground 0) x
def schedule : Decade.Schedule := fun t => (clock t,false)
def word (x t : Nat) := Decade.word x schedule t
def next (x : Nat) := word x 20
def round (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => next (round x k)

theorem step_word (x t : Nat) : word x (t+1)=Watched.tick (clock t) (word x t) := rfl

theorem first (x : Nat) : word x 8=Quick.next x := rfl

theorem follow (x : Nat) (t : Nat) (h : t≤9) :
    word x (8+t)=Decade.word (Quick.next x) Decade.cycle t := by
  induction t with
  | zero => exact first x
  | succ t ih =>
    rw [←Nat.add_assoc,step_word,Decade.word,ih (by omega)]
    have e : clock (8+t)=Decade.clock t :=
      (show ∀ i : Fin 9, clock (8+i.val)=Decade.clock i.val by decide) ⟨t,by omega⟩
    rw [e];rfl

variable {x : Nat}

private def locked (x : Nat) := x.testBit 0=false ∧ x.testBit 1=true

private theorem held (h : locked x) : locked (Watched.tick true x) := by
  unfold locked
  rw [Watched.tick_zero,show 1=0+1 by decide,Watched.tick_next,h.1,h.2]
  simp [localRule]

private theorem stable17 (h : Ready x) : locked (word x 17) := by
  rw [show 17=8+9 by decide,follow x _ (by decide)]
  have a := Decade.claim h.next
  refine ⟨a.1,?_⟩
  have b := a.2.1
  rw [Decade.next,show 10=9+1 by decide,Decade.word,Watched.tick_zero,a.1] at b
  change (false ^^ (false || _))=true at b
  simpa using b

private theorem stable19 (h : Ready x) : locked (word x 19) :=
  held (held (stable17 h))

theorem reset (h : Ready x) : Active (next x) := by
  have s := stable19 h
  have a : (next x).testBit 0=true := by
    rw [next,show 20=19+1 by decide,step_word,Watched.tick_zero,s.1,s.2];rfl
  have b : (next x).testBit 1=true := by
    rw [next,show 20=19+1 by decide,step_word,show 1=0+1 by decide,Watched.tick_next,s.1,s.2]
    simp [localRule]
  exact ⟨⟨b.trans a.symm,by simp [a]⟩,a⟩

theorem stable (h : Ready x) (k : Nat) : Ready (round x k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact (reset ih).1

theorem active (h : Active x) (k : Nat) : Active (round x k) := by
  cases k with
  | zero => exact h
  | succ k => exact reset (stable h.1 k)

theorem allowed (h : Ready x) (t : Nat) (l : t<20) (e : clock t=false) :
    (word x t).testBit 0=false := by
  rw [pulse] at e
  have a : t=7 ∨ t=19 := by simp at e;omega
  rcases a with rfl | rfl
  · exact h.at7.1
  exact (stable19 h).1

theorem show_at (h : Ready x) (t : Nat) (l : t≤20) :
    run (row x) t=packed (ground t) (word x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih (by omega),←restore t,Decade.one,step_word]
    unfold Decade.Matches
    cases e : clock t
    · rw [allowed h t (by omega) e]
    rfl

theorem pass (h : Ready x) : run (row x) 20=row (next x) := by
  rw [show_at h _ (by decide)]
  rfl

theorem full (h : Ready x) (k : Nat) : run (row x) (20*k)=row (round x k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,run_add,ih,pass (stable h k),round]

theorem phase (h : Ready x) (t : Nat) :
    run (row x) t=packed (ground (t%20)) (word (round x (t/20)) (t%20)) := by
  conv => lhs;rw [show t=20*(t/20)+t%20 by omega]
  rw [run_add,full h,show_at (stable h _) _ (by omega)]

theorem timing (h : Ready x) (t : Nat) : run (row x) t 0=clock t := by
  rw [phase h]
  change ground (t%20) 0=_
  rw [zero,clock,clock,Nat.mod_mod]

theorem low (h : Ready x) (t : Nat) (e : run (row x) t 0=false) :
    run (row x) t 1=false := by
  rw [timing h] at e
  rw [phase h]
  exact allowed (stable h (t/20)) _ (by omega) (by rw [clock,Nat.mod_mod];exact e)

end Rule30.Quick.Twenty
