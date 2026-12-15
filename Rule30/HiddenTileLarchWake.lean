import Rule30.HiddenTileLarchClock

/-! A receiver can sit under an exact two-ray profile. At each
revolution its own complete writer, return and empty aperture
are present. Either the profile continues, or it ends in a
physical contact which determines the next generated symbol. -/
namespace Rule30.HiddenTile.Larch
open Ruler (frame)
open Rotor.Front.Pair.Compass (stock bit)

def Approach (x : Row) (b : Bool) (t : Nat) :=
  (∀u<t,∀i,-1≤i → i≤0 → frame x u i=phase u i) ∧
  frame x t (-1)=false ∧ frame x t 0=(!b)
def Ring (x : Row) (t : Nat) := frame x t (-1)≠phase t (-1) ∧
  ∀u<t,frame x u (-1)=phase u (-1)
def read (x : Row) (w k : Nat) := frame x (trial w k)

variable {x : Row} {b : Bool} {w k d t : Nat}

theorem Approach.below (h : Approach x b t) (l : d≤t) :
    ∀i< -1,frame x d i=frame (watch x) d i := by
  induction d with
  | zero =>
    intro i e
    rw [Ruler.origin,Ruler.origin,watch,if_pos e]
  | succ d ih =>
    intro i e
    have g (j : Int) (f : j<1) : frame x d j=frame (watch x) d j := by
      by_cases v : j< -1
      · exact ih (by omega) j v
      exact (h.1 d (by omega) j (by omega) (by omega)).trans
        (watch.high _ _ _ (by omega)).symm
    rw [Ruler.add,Ruler.add,Rotor.tick,Rotor.tick,g _ (by omega),g _ (by omega),g _ (by omega)]

theorem phase.trial (w k : Nat) : phase (Larch.trial w k) (-1)=true := by
  rw [phase,stock,bit.same (j:=1) (by
    unfold Larch.trial beat
    rw [Nat.mul_assoc];omega)]
  decide

theorem Approach.first (h : Approach x b (trial w k)) (u : Nat) :
    Ring x u ↔ u=trial w k := by
  constructor
  · intro e
    rcases Nat.lt_trichotomy u (trial w k) with l|l|l
    · exact False.elim (e.1 (h.1 _ l _ (by omega) (by omega)))
    · exact l
    have f := e.2 _ l
    rw [h.2.1,phase.trial] at f
    contradiction
  rintro rfl
  exact ⟨by rw [phase.trial,h.2.1];decide,fun _ l => h.1 _ l _ (by omega) (by omega)⟩

theorem Ready.quiet (g : Ready x w) (l : size≤w) (k : Nat) :
    Test (read (watch x) w k) false := by
  have h : plate (read (watch x) w k) w := by
    intro i p u
    rw [read,g.cycle (by unfold size at *;omega) _ i p,Yew.closed,if_pos u]
  have q := h.output l
  rwa [jack,read,watch.high _ _ _ (by omega),phase.trial,Bool.true_or,Bool.not_true] at q

theorem Ready.fire (g : Ready x w) (l : size≤w) (h : Approach x b (trial w k))
    (a : d≤k) : Test (read x w d) (b && decide (d=k)) := by
  have m : trial w d≤trial w k := Nat.add_le_add_left (Nat.mul_le_mul_left _ a) _
  have f : plate (read x w d) w := by
    intro i p u
    rw [read,h.below m _ u,g.cycle (by unfold size at *;omega) _ i p,Yew.closed,if_pos u]
  have q := f.output l
  rcases Nat.lt_or_eq_of_le a with p|rfl
  · have v : trial w d<trial w k := by
      unfold trial
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left p
        (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))) _
    rw [decide_eq_false (by omega : d≠k),Bool.and_false]
    rwa [jack,read,h.1 _ v _ (by omega) (by omega),phase.trial,Bool.true_or,Bool.not_true] at q
  rw [decide_eq_true rfl,Bool.and_true]
  rwa [jack,read,h.2.1,h.2.2,Bool.false_or,Bool.not_not] at q

end Rule30.HiddenTile.Larch
