import Rule30.CompassRingBoundary

/-!
A complete growing trajectory. Every head is a one and all three
lines choose two ones, so the length after m events is exactly m+1.
This is an unbounded storage example, independent of the pilot.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Ring
open HeadPilot (q live)

def doubles : Plan.Target where
  prog := ⟨3,by decide,fun _ => [true,true]⟩
  mark := ⟨2,by decide⟩
  width := 2
  expands := Nat.le_refl _
  fits := fun _ => Nat.le_refl _

theorem snoc {d : Bank} {x : Row} {m t u : Nat}
    (a : Runs d x m t) (e : Event d (q.after x t) u) : Runs d x (m+1) (t+u) := by
  induction a with
  | start =>
    rw [q.origin] at e
    rw [Nat.zero_add u]
    exact .more (t:=u) (u:=0) e .start
  | @more x r k a f _ ih =>
    rw [q.plus] at e
    rw [Nat.add_assoc r a u]
    exact .more (t:=r) (u:=a+u) f (ih e)

theorem growth (m : Nat) :
    ∃ t, Runs (compile doubles) (code.row [true]) m t ∧
      q.after (code.row [true]) t=row m (List.replicate (m+1) true) := by
  induction m with
  | zero => exact ⟨_,.start,by rw [q.origin,encoded];rfl⟩
  | succ m ih =>
    obtain ⟨t,a,g⟩ := ih
    obtain ⟨u,e,_⟩ := available (rules doubles) m true (List.replicate m true)
    rw [List.replicate_succ] at g
    refine ⟨t+u,snoc a (by rw [g];exact e),?_⟩
    rw [q.plus,g,result e]
    change row (m+1) (List.replicate m true++List.replicate 2 true)=_
    rw [List.replicate_append_replicate]

theorem unbounded (n : Nat) :
    ∃ m t w, n<w.length ∧ Runs (compile doubles) (code.row [true]) m t ∧
      q.after (code.row [true]) t=row m w := by
  obtain ⟨t,e,h⟩ := growth n
  exact ⟨n,t,List.replicate (n+1) true,by simp,e,h⟩

end Rule30.Rotor.Front.Pair.Compass.Ring
