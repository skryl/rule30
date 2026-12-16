import Rule30.MovingReelBobbin
import Rule30.ForwardLoomBobbinNonregular

/-! Exact exhaustion in the ordinary cyclic tag source. -/
namespace Rule30.MovingReel.Peel
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo
open ForwardLoom.Bobbin.Fifo.Depth
open HiddenTile.Ivy.Fifo (Word line)

def queue (i j n : Nat) := read (input i j) (stamp (input i j) (2+n))

theorem generation (i j n : Nat) :
    queue i j n=turns (pairAt i j) n := by
  rw [queue,ForwardLoom.Bobbin.Fifo.exact,turns.add,install]

theorem active {i j n : Nat} (a : n≤i) :
    (queue i j n).ones≠[] := by
  rw [generation]
  by_cases b : n≤j
  · rw [together a b]
    simp [pairAt,digits,large]
  rw [remaining (by omega) a]
  simp [alone,digits,large]

theorem nextEnd {i j : Nat} (a : j≤i) :
    queue i j (i+1)=⟨4,[]⟩ := by rw [generation,ready a]

def finishAt (i j : Nat) := stamp (input i j) (2+i+2)

/-- First actual blank. The final generation with no high bits is
consumed before marking completion. -/
theorem emptied {i j : Nat} (a : j≤i) (t : Nat) :
    line source (input i j) t=[] ↔ finishAt i j≤t := by
  let w := input i j
  let u := stamp w (2+i)
  have f : (read w (u+(line source w u).length)).ones=[] := by
    change (queue i j (i+1)).ones=[]
    rw [nextEnd a]
  have p : line source w u≠[] := by
    intro h
    have z : (read w u).ones≠[] := active (j:=j) (Nat.le_refl i)
    rw [ForwardLoom.Bobbin.Fifo.read,h] at z
    exact z rfl
  have e : finishAt i j=u+(line source w u).length+
      (line source w (u+(line source w u).length)).length := rfl
  rw [e]
  change line source w t=[] ↔ _
  by_cases b : u+(line source w u).length≤t
  · have z := ForwardLoom.Bobbin.Fifo.finish f (t-(u+(line source w u).length))
    rw [Nat.add_sub_of_le b] at z
    rw [z]
    omega
  refine iff_of_false ?_ (by omega)
  intro h
  by_cases c : t≤u
  · have k := ForwardLoom.Bobbin.blank w t (u-t) h
    rw [Nat.add_sub_of_le c] at k
    exact p k
  have k := (ForwardLoom.Bobbin.offset w (line source w u) [] u (t-u)
    (List.append_nil _).symm (by omega)).1
  rw [Nat.add_sub_of_le (by omega)] at k
  exact k h

theorem never {i j : Nat} (a : i<j) (t : Nat) :
    line source (input i j) t≠[] := fun h => Nat.not_le.mpr a ((order i j).mp ⟨t,h⟩)

/-- Even restricted to these two blocks, distinct left depths
can always be distinguished by a common right completion. -/
theorem distinct {α : Type} (f : α → Bool → α) (q : α) (accept : α → Prop)
    (u v : Nat → Word)
    (valid : ∀i j,accept ((u i++v j).foldl f q) ↔ stops (input i j))
    (i j : Nat) (a : (u i).foldl f q=(u j).foldl f q) : i=j := by
  have e (k : Nat) : k≤i ↔ k≤j := by
    rw [←order,←order,←valid,←valid,List.foldl_append,List.foldl_append,a]
  exact Nat.le_antisymm ((e i).mp (Nat.le_refl _)) ((e j).mpr (Nat.le_refl _))

theorem nonregularTags (m : Nat) (f : Fin m → Bool → Fin m) (q : Fin m)
    (accept : Fin m → Prop) :
    ¬∀i j,accept ((leftTags i++rightTags j).foldl f q) ↔ stops (input i j) :=
  fun h=>infinite m _ (distinct f q accept _ _ h)

end Rule30.MovingReel.Peel
