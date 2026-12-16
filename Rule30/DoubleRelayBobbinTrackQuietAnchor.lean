import Rule30.DoubleRelayBobbinTrackQuietPatch

/-! The tail counter at a generation boundary is the next boundary.
It is read without comparing it to the current command or inspecting
the tape. At exhaustion the numerical boundary stays fixed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor
open HiddenTile.Ivy
open Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false

def index (p : CTS.Program) (m : Nat) (x : Row) : Nat → Nat
  | 0 => 0
  | j+1 => (hands p m x (index p m x j)).extent

def arrival (p : CTS.Program) (w : Word) := index p w.length (board w)

private theorem exact_extent (p : CTS.Program) (w : Word) (k : Nat)
    (h : ∀i,i<k → line p w i≠[]) :
    (hands p w.length (board w) k).extent=k+(line p w k).length := by
  cases k with
  | zero => exact (Nat.zero_add _).symm
  | succ k =>
    have g := aligned p w k
    have e := g.2 (h k (by omega))
    rw [hands,read g,Fifo.tick,advance]
    cases a : line p w k with
    | nil => exact False.elim (h k (by omega) a)
    | cons b u =>
      rw [a,List.length_cons] at e
      cases b <;> simp [Fifo.takeOne,e] <;> omega

theorem boundary (p : CTS.Program) (w : Word) (j : Nat) :
    (∀i,i<arrival p w j → line p w i≠[]) ∧
    arrival p w (j+1)=arrival p w j+(line p w (arrival p w j)).length := by
  suffices a : ∀i,i<arrival p w j → line p w i≠[] from
    ⟨a,exact_extent p w _ a⟩
  induction j with
  | zero => intro i h;exact False.elim ((Nat.not_lt_zero i) h)
  | succ j ih =>
    have v : arrival p w (j+1)=arrival p w j+(line p w (arrival p w j)).length :=
      exact_extent p w _ ih
    intro i l
    by_cases b : i<arrival p w j
    · exact ih _ b
    rw [v] at l
    let z := Fifo.config p w (arrival p w j)
    have a : i-arrival p w j<z.tape.length := by
      change i-arrival p w j<(line p w (arrival p w j)).length
      omega
    rw [show i=arrival p w j+(i-arrival p w j) by omega,Fifo.line,Fifo.config,Code.plus]
    exact Timing.before_generation z a

theorem step (p : CTS.Program) (w : Word) (j : Nat) :
    arrival p w j ≤ arrival p w (j+1) := by
  rw [(boundary p w j).2];omega

theorem reached (p : CTS.Program) (w : Word) (j : Nat) :
    Fifo.config p w (arrival p w j)=Code.epoch (CTS.initial p w) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [(boundary p w j).2,Code.epoch,←ih]
    change iterateSource CTS.next _ (_+(Fifo.config p w (arrival p w j)).tape.length)=_
    rw [Code.plus]
    exact Code.cycle _

theorem lock {p : CTS.Program} {w : Word} {j : Nat}
    (h : line p w (arrival p w j)=[]) (r : Nat) :
    arrival p w (j+r)=arrival p w j := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Nat.add_succ,(boundary p w _).2,ih,h];rfl

theorem at_round (c : Weave.Table) (w : Word) (j : Nat) :
    line (Weave.program c) (Weave.input w)
      (arrival (Weave.program c) (Weave.input w) (2*j)) =
        Weave.input (Weave.state c (false,w) j).2 := by
  rw [Fifo.line,reached]
  exact congrArg CTS.Config.tape (Weave.at_round c (false,w) j)

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor
