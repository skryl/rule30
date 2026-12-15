import Rule30.CompassGrowthCounterStoredInput

/-!
One time law for all encoded programs and one-site alternatives.
Only the observed row and a bound on its support persist between
instructions. The reader reconstructs the complete finite table
and both amounts at every post-write date.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored
open Ruler (frame add)

def state (u : Window) := iterateSource follow u

def elapsed (u : Window) : Nat → Nat
  | 0 => 0
  | n+1 => cost u+elapsed (follow u) n

variable {k : Nat} {p : Program k} {c : State k} {u : Window}

theorem Live.advance (h : Live p c u) :
    0<cost u ∧ Live p (Two.step p c) (follow u) :=
  ⟨by unfold cost;omega,h.observe.2.2.2.2.2⟩

theorem Live.times (h : Live p c u) :
    cost u=Fast.cost (program p) u ∧ follow u=Fast.follow (program p) u := by
  have j : jump (post u)=Fast.jump (program p) (post u) := by rw [jump,h.access]
  rw [cost,follow,move,j]
  exact ⟨rfl,rfl⟩

theorem Live.paths (h : Live p c u) (n : Nat) :
    state u n=Fast.state (program p) u n ∧
      elapsed u n=Fast.elapsed (program p) u n := by
  induction n generalizing c u with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih h.advance.2
    change state (follow u) n=Fast.state _ (Fast.follow _ _) n ∧ _
    rw [a,elapsed,Fast.elapsed,b,h.times.1,h.times.2]
    exact ⟨rfl,rfl⟩

theorem Live.trajectory (h : Live p c u) (n : Nat) :
    let v := state u n
    let t := elapsed u n
    Live p (source p c n) v ∧ v.data=frame u.data t ∧ n≤t := by
  have d := Fast.trajectory h n
  rw [same_source] at d
  rw [h.paths n |>.1,h.paths n |>.2]
  exact d

theorem Live.schedule (h : Live p c u) (n : Nat) :
    0<cost (state u n) ∧ elapsed u n+cost (state u n)=elapsed u (n+1) := by
  have a := (h.trajectory n).1.times.1
  rw [a,(h.paths n).1,(h.paths n).2,(h.paths (n+1)).2]
  exact Fast.schedule h n

theorem Live.visits (h : Live p c u) (n : Nat) :
    let v := state u n
    let d := source p c n
    let z := post v
    z.data=frame u.data (elapsed u n+1) ∧
      report z=⟨k,p,d⟩ ∧ bit z=expected p d ∧
      relay z=⟨k,p,source p c (n+1)⟩ ∧ (alarm z=true ↔ Two.stopped p d) ∧
      0<cost v ∧ elapsed u n+cost v=elapsed u (n+1) := by
  obtain ⟨a,e,_⟩ := h.trajectory n
  obtain ⟨f,b,j,t,_⟩ := a.observe
  refine ⟨?_,f,b,?_,t,h.schedule n⟩
  · rw [add,←e];rfl
  rw [source,Stop.successor];exact j

def visit (w : Pulse.Word) (n : Nat) := post (state (start w) n)

theorem loop (p : Program k) (c : State k) (n : Nat) :
    let w := input p c
    let v := state (start w) n
    let z := visit w n
    let d := source p c n
    z.data=frame (code.row w) (elapsed (start w) n+1) ∧
      report z=⟨k,p,d⟩ ∧ bit z=expected p d ∧
      relay z=⟨k,p,source p c (n+1)⟩ ∧ (alarm z=true ↔ Two.stopped p d) ∧
      0<cost v ∧ elapsed (start w) n+cost v=elapsed (start w) (n+1) := by
  dsimp only [visit]
  rw [started,prepare]
  exact (installed p c).visits n

theorem equivalent (p : Program k) (c : State k) :
    Halts (Two.step p) (Two.stopped p) c ↔ ∃ n, alarm (visit (input p c) n)=true := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,(loop p c n).2.2.2.2.1.mpr h⟩
  rintro ⟨n,h⟩
  exact ⟨n,(loop p c n).2.2.2.2.1.mp h⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored
