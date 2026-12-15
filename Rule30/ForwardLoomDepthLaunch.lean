import Rule30.ForwardLoomDepthRounds

/-! The very first possible mark on tied operands follows the
raw sweep, all full halving passes, and the final even U prefix. -/
namespace Rule30.SparseTag.Depth
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state)

def rest (m : Nat) := stream (arm (core m) true)++stream (group (core m/2))
def opening (m : Nat) (b : Bool) := atPhase 0 (token (Duel.tag b)++rest m)
def payload (m : Nat) (b : Bool) :=
  b::false::false::false::(rest m++if b then [] else token (some false))

variable (m : Nat) (b : Bool)

theorem exposed : Walk (stage (core m) b) (7*core m) (opening m b) := by
  have h : Pass 0 (group (core m)) 0 (group (core m/2)) False := by
    have f := twice (core m/2)
    rw [show 2*(core m/2)=core m by have := (factor m).2.1;omega] at f
    exact f
  have f := Walk.sweep h (token (Duel.tag b)++stream (arm (core m) true))
  rw [lineSize,count,List.append_assoc] at f
  rw [stage,line,arm,List.append_assoc,stream_append,
    show stream ([Duel.tag b]++arm (core m) true)=token (Duel.tag b)++stream (arm (core m) true)
      from rfl]
  exact f

theorem reaches : Walk (CTS.initial program (raw m m b)) (joint m) (opening m b) :=
  ((initial m b).compose (descent m b)).compose (exposed m b)

theorem frontier : Walk (opening m b) 3 (atPhase 3 (payload m b)) := by
  constructor
  · cases b
    · rfl
    simp only [payload,if_pos,List.append_nil]
    rfl
  intro j l z
  have a := congrArg Fin.val z.1
  have q : j=3 := by
    rcases (by omega : j=0 ∨ j=1 ∨ j=2) with rfl|rfl|rfl <;> cases b <;> exact a
  omega

theorem complete : Walk (CTS.initial program (raw m m b)) (index m)
    (atPhase 3 (payload m b)) :=
  (reaches m b).compose (frontier m b)

theorem generated :
    state program (raw m m b) (index m)=atPhase 3 (payload m b) := (complete m b).1

theorem path : Couple.Path target (raw m m b) (index m) :=
  fun j h => ⟨(complete m b).live (by cases b <;> simp [atPhase,payload]) j h,
    (complete m b).2 j h⟩

theorem sampled : Mark (state program (raw m m b) (index m)) ↔ b=true := by
  rw [generated]
  change (target.mark=target.mark ∧ some b=some true) ↔ _
  simp

theorem firstMark : Mark (state program (raw m m true) (index m)) ∧
    ∀j<index m,¬Mark (state program (raw m m true) j) :=
  ⟨(sampled m true).mpr rfl,(complete m true).2⟩

end Rule30.SparseTag.Depth
