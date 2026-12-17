import Rule30.BobbinLogicReelSource

/-! A finite source template. Its only data-dependent instruction supplies
one copy of the two-lane generator with unchanged raw operands. All copies
run at once. The outer timing words have independent phase-four boundaries. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reel.Dial
open Drift (Sends flat)
open Action (rep)
set_option Elab.async false

inductive Form
  | literal (w : Tape)
  | pulse
  | join (left right : Form)

/-- Template interpretation at the end of the additions. -/
def material (N : Nat) : Form → Tape
  | .literal w => w
  | .pulse => ticks 3 N
  | .join a b => material N a ++ material N b

/-- The actual source uses the same independent input blocks throughout.
The compiler is never given their sum or a selector value. -/
def install (r m n : Nat) : Form → Tape
  | .literal w => Drift.deposit (6*r+49) w
  | .pulse => (offer r 2 [] m n).ones
  | .join a b => install r m n a ++ install r m n b

theorem pulse (r m n : Nat) :
    Sends (flat (6*r+49)) (offer r 2 [] m n).ones (flat (6*r+49)) (ticks 3 (total r m n)) := by
  have d : Sends [2] [2] [2] [3] := by apply sound; decide +kernel
  have e := (combine r m n).thenRun (copies d _)
  have h := ((front_ok (sourcePath r 2) []).join e).join (rear_ok (exitPath r 2))
  rw [show (sourcePath r 2).length = 6*r+49 by
        rw [sourcePath,List.length_append,List.length_append,clock_size]; rfl,
      show (exitPath r 2).length = 6*r+49 by
        rw [exitPath,List.length_append,List.length_append,clock_size]; rfl,
      List.nil_append,List.append_nil] at h
  exact h

theorem prepare (r m n : Nat) (f : Form) :
    Sends (flat (6*r+49)) (install r m n f) (flat (6*r+49)) (material (total r m n) f) := by
  induction f with
  | literal w => exact Drift.deposit_ok _ _
  | pulse => exact pulse ..
  | join a b i j => exact i.join j

theorem compiled (r m n : Nat) (f : Form) :
    turns ⟨4,install r m n f⟩ (6*r+49) = ⟨4,material (total r m n) f⟩ := by
  have h := prepare r m n f
  rw [Spool.held h.1,←Drift.flat,h.2]

/-- Wrap one template with fixed controls, exposing arbitrary interior
phases and depositing arbitrary fixed words on either side. -/
def enclose (s t a b : Tape) (f : Form) : Form :=
  .join (.join (.literal (front s a)) f) (.literal (Drift.convert t (flat t.length) b))

theorem enclose_ok {s t w : Tape} {f : Form} {N d : Nat} (e : s.length = d)
    (h : Sends s (material N f) t w) (a b : Tape) :
    Sends (flat d) (material N (enclose s t a b f)) (flat d) (a ++ w ++ b) := by
  have l : t.length = d := by rw [←h.1,Action.length,e]
  have k := ((front_ok s a).join h).join
    (Drift.realizes t (flat t.length) b (by rw [flat,List.length_replicate]))
  unfold Drift.Sends at k
  refine ⟨?_,?_⟩
  · rw [←e]
    exact k.1.trans (congrArg flat (l.trans e.symm))
  · rw [←e]
    exact k.2

end Rule30.ForwardLoom.Bobbin.Fifo.Reel.Dial
