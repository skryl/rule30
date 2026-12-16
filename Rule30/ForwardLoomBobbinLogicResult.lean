import Rule30.ForwardLoomBobbinLogicTap

namespace Rule30.ForwardLoom.Bobbin.Logic

open HiddenTile.Ivy.Fifo (Word line config)

open Rotor.Front.Pair.Compass

/-- A report is an event of the existing moving Queue reader. -/
def Exhausted (w : Word) := ∃ m t,
  Queue.Report source.size (Queue.data source).length (seed w) m t

theorem nand (a b : Bool) : Exhausted (pair a b) ↔ ¬(a=true ∧ b=true) := by
  rw [Exhausted,seed,←Queue.observer]
  constructor
  · rintro ⟨k,h⟩
    exact ((exact a b k).mp h).1
  intro g
  exact ⟨_,(exact a b _).mpr ⟨g,Nat.le_refl _⟩⟩

def Shows (w : Word) (k : Nat) (a : Bool) :=
  (∃ s≥k, Visit w k s) ∧ ∀ s, Visit w k s → read w k s=a

theorem expose {w v : Word} {k : Nat} {a : Bool} (e : line source w k=bit a++v) :
    Shows w k a := by
  refine ⟨real ?_,fun _ h => literal h e⟩
  rw [e]
  cases a <;> exact List.cons_ne_nil _ _

theorem independent (u v : Word) (a : Bool) (k : Nat) :
    let w := u++a::v
    Shows (tape w) (5*((w.length+w.length)*k+u.length)) a ∧
    Shows (tape w) (5*((w.length+w.length)*k+w.length+u.length)) (!a) :=
  ⟨expose (item u v a k),expose (reread u v a k)⟩

theorem norBit (a b : Bool) : Shows (gate a b) 83 (nor a b) := by
  have h := rotate a b
  rw [List.append_assoc] at h
  exact expose h

set_option exponentiation.threshold 300 in
theorem before (a b : Bool) {s t : Nat}
    (c : Visit (gate a b) 83 s) (d : Visit (gate a b) 86 t) :
    whenRead 83 s<t := by
  have l : Queue.body (bit (nor a b)++[false]++Y)+1+11 <
      2^9*(Queue.body ([false,false,false]++Y++(if nor a b then P else Z))+1) := by
    cases a <;> cases b <;> decide +kernel
  have u := age c
  have v := age d
  rw [rotate] at u
  rw [used,show 3*86=3*83+9 from rfl] at v
  suffices q.P*Queue.launch 0 (gate a b)+whenRead 83 s<
      q.P*Queue.launch 0 (gate a b)+t from Nat.lt_of_add_lt_add_left this
  rw [whenRead,←Nat.add_assoc,u,v,←Nat.mul_add]
  apply Nat.mul_lt_mul_of_pos_left _ (q.e.positive q.i)
  rw [Queue.formula,Queue.formula,Nat.pow_add,←Nat.mul_add,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left l (Nat.two_pow_pos _)

/-- One unmodified Rule 30 orbit on fixed blank exteriors. The table
and physical read rule are shared by all four input pairs. -/
theorem feedback (a b : Bool) :
    Shows (gate a b) 83 (nor a b) ∧
    (∃ t≥86, Visit (gate a b) 86 t) ∧
    ∀ s t, Visit (gate a b) 83 s → Visit (gate a b) 86 t →
      whenRead 83 s<t ∧ Ruler.frame (seed (gate a b)) t=q.deck 258
        ([false,false,false]++Y++(if read (gate a b) 83 s then P else Z)) := by
  refine ⟨norBit a b,real (live a b 86 (by decide)),?_⟩
  intro s t c d
  refine ⟨before a b c d,?_⟩
  rw [row d,used,(norBit a b).2 s c]

end Rule30.ForwardLoom.Bobbin.Logic
