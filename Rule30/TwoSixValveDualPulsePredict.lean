import Rule30.TwoSixValveDualPulseDivider

/-!
The rolling divider needs its next clock symbol. Compute just
that symbol from the present three-cell neighborhood. This
keeps the one-tick warning with no trailing-word storage.
-/
namespace Rule30.Two.Six.Valve.Dual.Pulse
open Arithmetic (Tape)
open Ray.Field (Board Calibrated)
open Track (Line Port First)
open Learn (Cursor Position project)

def extend (X : History) (k : Nat) (j : Int) : Tape := fun t =>
  if t≤k then X t j else localBit (X k) j

def due (X : History) (z : Cursor) (u : Position) (goal : Tape) (k : Nat) :=
  Learn.clock (extend X k (z.sites (u.width-1))) u.width u.now (k+1-u.now) &&
    decide (∀ j : Fin 6, localBit (X k) (z.sites (u.width+j.val))=goal j.val)

variable {s : Board} {z : Line} {u : Port} {k i a w t lag : Nat} {goal : Tape}

theorem predict_clock (s : Board) (j : Int) (w : Nat) (h : a≤k+1) :
    Learn.clock (extend (actual s) k j) w a (k+1-a)=
    Learn.clock (Pipe.live s j) w a (k+1-a) := by
  apply Learn.clock_local
  intro t _ l
  by_cases e : t≤k
  · exact if_pos e
  rw [extend,if_neg e,show t=k+1 by omega]
  exact (one s.row k j).symm

theorem predict (s : Board) (z : Cursor) (u : Position) (goal : Tape) (h : u.now≤k+1) :
    due (actual s) z u goal k=Learn.contacts s z u 6 goal (k+1) := by
  rw [due,Learn.contacts,predict_clock s _ _ h]
  simp only [actual,←one]
  rfl

theorem fixed (h : Calibrated s) (f : Track.Found s (u.width+6) z)
    (g : 2+i+2<u.width) (l : k<t) :
    due (edit s (t-1) (z.sites i)) (project z) (Learn.strip u) goal k=
      due (actual s) (project z) (Learn.strip u) goal k := by
  have ext (j : Nat) (lo : u.width-1≤j) (hi : j<u.width+6) :
      localBit (edit s (t-1) (z.sites i) k) (z.sites j)=localBit (actual s k) (z.sites j) := by
    have m := gap h (show i≤j by omega)
    rw [f.taps h (by omega),f.taps h hi,localBit,localBit]
    congr 1 <;> apply west <;> omega
  have c : Learn.clock (extend (edit s (t-1) (z.sites i)) k (z.sites (u.width-1)))
      u.width u.now (k+1-u.now)=Learn.clock (extend (actual s) k (z.sites (u.width-1)))
      u.width u.now (k+1-u.now) := by
    apply Learn.clock_local
    intro j _ y
    unfold extend
    split
    · exact protected_tap h f (i:=i) (d:=1) (by omega) (by omega)
    exact ext _ (by omega) (by omega)
  have e (j : Fin 6) := ext (u.width+j.val) (by omega) (by omega)
  simp only [due,project,Learn.strip,c,e]

theorem due_first (h : Track.Valid s u) (f : Track.Found s (u.width+6) z)
    (g : 2+i+2<u.width) (l : First (Track.check s z u 6 goal) (Track.launch u z lag) t) :
    First (due (actual s) (project z) (Learn.strip u) goal) (Track.launch u z lag-1) (t-1) ∧
    First (due (edit s (t-1) (z.sites i)) (project z) (Learn.strip u) goal)
      (Track.launch u z lag-1) (t-1) := by
  have e := (Learn.position_first h f (by decide)).mpr l
  have a : u.now<Track.launch u z lag := by unfold Track.launch;omega
  have b := e.1
  suffices q : First (due (actual s) (project z) (Learn.strip u) goal)
      (Track.launch u z lag-1) (t-1) from
    ⟨q,first_equal q (fun _ _ r => fixed h.1 f g (by omega))⟩
  refine ⟨by omega,?_,?_⟩
  · rw [predict _ _ _ _ (by unfold Learn.strip;dsimp;omega),Nat.sub_add_cancel (by omega)]
    exact e.2.1
  intro k r y
  rw [predict _ _ _ _ (by unfold Learn.strip;dsimp;omega)]
  exact e.2.2 _ (by omega) (by omega)

end Rule30.Two.Six.Valve.Dual.Pulse
