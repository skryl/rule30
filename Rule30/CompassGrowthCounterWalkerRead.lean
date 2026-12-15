import Rule30.CompassGrowthCounterCursorTrack

/-!
Recover the last observed row from a later crop, with the number
of intervening ticks given by the displacement of a cursor. Left
permutivity gives the inverse from the blank upper half-line.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Clock.Walker
open Ruler (frame add)
open Scale.Fresh (Ready)

def rewind (z : Row) : Nat → Row
  | 0 => z
  | n+1 => Table.reverse (rewind z n) 1

theorem undo {x : Row} {r : Int} (a : Ready x r) (n : Nat) :
    rewind (frame x n) n=x := by
  induction n generalizing x r with
  | zero => exact Ruler.origin _
  | succ n ih =>
    rw [rewind,show n+1=1+n by omega,add,ih (a.after 1)]
    exact recover a (a.high _ (by decide)) (fun _ _ => rfl)

def past (s : Crop) (j : Nat) : Window :=
  ⟨rewind (align s).data j,(align s).bound⟩

variable {s : Nat → Crop} {x : Row} {w : Nat}

theorem readback (a : Motion s x) (g : Top x) (h : Ready x (-↑w)) (t j : Nat) :
    jump (past (s (t+j)) j)=jump (align (s t)) := by
  let v := Window.mk (frame x t) (w+2*t)
  have e := h.after t
  rw [show -(w:Int)-2*↑t= -↑(w+2*t:Nat) by omega] at e
  have f : v.width=w+2*t := measured e (Nat.le_refl _)
  have b : Ready v.data (-↑v.width) := by rw [f];exact e
  have y := (observe (a t) g b (show v.data=frame x t from rfl)).2.2.2
  obtain ⟨d,z⟩ := a (t+j)
  obtain ⟨r,l⟩ := aligned z (g.after (t+j))
  let o := s (t+j)
  have m : d≤o.radius := by rw [←r,right];unfold o;omega
  have i : v.width≤2*o.radius := by
    by_cases q : v.width≤2*o.radius
    · exact q
    have p := (h.after (t+j)).edge.1
    have q0 := z.2 (-(w:Int)-2*↑(t+j:Nat)+↑d) (Or.inl (by unfold o at *;omega))
    rw [z.1] at q0
    simp only [Int.add_sub_cancel] at q0
    rw [p] at q0
    contradiction
  rw [y,past,l,add,undo e]
  exact (padded v b i).2.2.2

/-- The outbound portion of every excursion can read its own departure. -/
def Clear (s : Nat → Crop) :=
  ∀ t, remaining s 1 t=0 → ∀ j, 2*j≤1+jump (align (s t)) →
    jump (past (s (t+j)) j)=jump (align (s t))

theorem clear {k : Nat} (p : Program k) (c : State k)
    (a : Stream s (code.row (input p c))) : Clear s := by
  intro t _ j _
  have g : Top (code.row (input p c)) := by rw [prepare];exact upper p c
  exact readback a.motion g (Cursor.seed p c) t j

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Clock.Walker
