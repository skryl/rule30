import Rule30.MovingReelSparkContact

/-!
Only the site storing the marker changes. An exact finite cone
allows arbitrary bits at the eastern edge on every subsequent tick.
-/
namespace Rule30.MovingReel.Spark
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Growth (replace)
open Rotor.Front.Pair.Compass.Queue.Flare (lit first)
open Center.Reverse (word)
open Cancel.Feedback (slide on slide_word extend)

def altered (z : Row) := replace z 9 (!(z 9))
def pairs (i w : Nat) := [slide (33-i) w,slide (33-i) (w+2^(34-i))]
def front (a : Bool) : Nat → List Nat
  | 0 => [word (altered (sample a)) (-22) 34]
  | i+1 => ((front a i).flatMap (pairs i)).eraseDups

set_option maxRecDepth 4096 in
private theorem checkedLight (a : Bool) (i : Fin 21) :
    ∀w∈front a i.val,on i.val w ↔ a=false ∧ i.val=20 := by
  unfold on
  cases a <;> decide +revert +kernel

set_option maxRecDepth 4096 in
private theorem checkedCarry (a : Bool) :
    ∀w∈front a 11,w.testBit 17=(!a) := by cases a <;> decide +kernel

private theorem keep (w : Nat) (s v : List Nat) (h : w∈s ∨ w∈v) :
    w∈List.eraseDups.loop s v := by
  induction s generalizing v with
  | nil => simpa [List.eraseDups.loop] using h
  | cons x s ih =>
    rw [List.eraseDups.loop]
    rw [List.mem_cons] at h
    split
    · rename_i m
      apply ih
      rcases h with (rfl|g)|g
      · exact .inr (List.mem_of_elem_eq_true m)
      · exact .inl g
      exact .inr g
    apply ih
    rcases h with (rfl|g)|g
    · exact .inr List.mem_cons_self
    · exact .inl g
    exact .inr (List.mem_cons_of_mem _ g)

variable {a : Bool} {z : Row} {k : Nat}

def Inside (z : Row) (a : Bool) (k : Nat) := word z (-22+↑k) (34-k)∈front a k

theorem Inside.next (h : Inside z a k) (l : k<20) : Inside (step z) a (k+1) := by
  rw [Inside,front,show -22+↑(k+1:Nat)=(-22:Int)+↑k+1 by omega,
    show 34-(k+1)=33-k by omega,slide_word,show 33-k+2=34-k+1 by omega]
  apply keep _ _ [] (.inl _)
  apply List.mem_flatMap.mpr
  refine ⟨_,h,?_⟩
  rcases extend z (-22+↑k) (34-k) with e|e <;> simp [pairs,e]

theorem Inside.travel (h : Inside z a 0) (l : k≤20) : Inside (run z k) a k := by
  induction k with
  | zero => exact h
  | succ k ih => exact (ih (by omega)).next (by omega)

theorem Inside.hits (h : Inside z a 0) (l : k≤20) :
    lit (run z k) ↔ a=false ∧ k=20 := by
  have e := checkedLight a ⟨k,by omega⟩ _ (h.travel l)
  dsimp only [on] at e
  rw [Center.word_bit _ _ (by omega),Center.word_bit _ _ (by omega),
    Center.word_bit _ _ (by omega),Center.word_bit _ _ (by omega),
    show (-22:Int)+↑k+↑(20-k:Nat)= -2 by omega,show (-22:Int)+↑k+↑(21-k:Nat)= -1 by omega,
    show (-22:Int)+↑k+↑(22-k:Nat)=0 by omega,show (-22:Int)+↑k+↑(23-k:Nat)=1 by omega] at e
  exact e

theorem Inside.carry (h : Inside z a 0) : run z 11 6=(!a) := by
  have e := checkedCarry a _ (h.travel (by decide))
  rw [Center.word_bit _ _ (by decide)] at e
  exact e

end Rule30.MovingReel.Spark
