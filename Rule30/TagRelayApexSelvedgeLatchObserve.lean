import Rule30.TagRelayApexSelvedgeLatchRun

/-!
During storage the column agrees on every input and every edit
history. The final query asks for the current bit. Both detectors
listen continuously and the raw column distinguishes the answers
at just one physical tick.
-/
namespace Rule30.TagRelay.Apex.Selvedge.Latch
open HiddenTile.Holly.Home.Sixteen (Ready)
open Beacon (Seen Fits found)
set_option Elab.async false

def query (q : Bool) := if q then 5 else 6
def line (n : Nat) (q : Bool) := holds n++[command (query q)]
def report (n : Nat) (q : Bool) := elapsed n+period (query q)+2109
def boardAt (n : Nat) (q s : Bool) := board (line n q) (slot s)
def west (n : Nat) (q : Bool) := Sequence.lay [command (query q)] (finish (adjust (line n q)))

theorem source (n : Nat) (q s : Bool) :
    Ready (boardAt n q s) (Sequence.lay (holds n) (west n q)) (slot s) := by
  have e := initial (line n q) (slot s)
  unfold Installed supplyRow line at e
  rw [Sequence.lay_append] at e
  exact e

theorem actual (n : Nat) (q s : Bool) :
    Ready (run (boardAt n q s) (elapsed n)) (west n q) (slot s) := by
  have e := Sequence.send (cs:=holds n) (source n q s)
  rwa [size,retains] at e

private theorem fits (q : Bool) (n : Nat) : ∀c,c∈line n q → Fits true c := by
  have small (a : Nat) (l : a≤100) : Fits true (command a) := by
    intro x y i h
    exact Beacon.basic (wide:=true) (k:=a) l h
  induction n with
  | zero =>
    intro c h
    rw [show c=command (query q) from List.mem_singleton.mp h]
    exact small _ (by cases q <;> decide)
  | succ n ih =>
    intro c h
    change c∈command 15::line n q at h
    rcases List.mem_cons.mp h with rfl|z
    · exact small _ (by decide)
    exact ih _ z

private theorem longer (q : Bool) : 2109<(command (query q)).cost := by
  cases q <;> decide

theorem selects (q s : Bool) : (command (query q)).state (slot s)=5 ↔ s=q :=
  by decide +revert +kernel

theorem seen (n : Nat) (q s : Bool) (t : Nat) :
    Seen (line n q) (slot s) t ↔ s=q ∧ t=report n q := by
  have no : slot s≠5 := by cases s <;> decide
  induction n generalizing t with
  | zero =>
    change Seen [command (query q)] _ _ ↔ _
    have e : report 0 q=(command (query q)).cost+2109 := by cases q <;> rfl
    by_cases h : t<(command (query q)).cost
    · rw [Beacon.origin h]
      exact iff_of_false (fun z => no z.1) (by omega)
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    rw [Beacon.next (longer q),e,Nat.add_left_cancel_iff]
    simp [Seen,Sequence.eval,Sequence.size,selects,and_comm]
  | succ n ih =>
    change Seen (command 15::line n q) _ _ ↔ _
    have e : report (n+1) q=(command 15).cost+report n q := by
      rw [show (command 15).cost=17982 by rfl]
      unfold report elapsed
      omega
    by_cases h : t<(command 15).cost
    · rw [Beacon.origin h]
      exact iff_of_false (fun z => no z.1) (by omega)
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    rw [Beacon.next (by decide : 2109<(command 15).cost),phase,e,Nat.add_left_cancel_iff]
    exact ih u

theorem launch (n : Nat) (q s dense : Bool) (t : Nat) :
    found true dense (boardAt n q s) t ↔ s=q ∧ t=report n q :=
  (Beacon.board (fits q n) dense _ t).trans (seen _ _ _ _)

theorem difference (q a b : Bool) (t : Nat) :
    Flip.differences [command (query q)] (slot a) (slot b) t ↔
      a≠b ∧ t=period (query q)+2115 := by
  have z : 2115<(command (query q)).cost := by cases q <;> decide
  rw [Flip.advance z]
  have u : ¬Flip.marks (slot a) (slot b) := by unfold Flip.marks;decide +revert +kernel
  have r : Flip.marks ((command (query q)).state (slot a))
      ((command (query q)).state (slot b)) ↔ a≠b := by clear u;unfold Flip.marks;decide +revert +kernel
  have e : (command (query q)).cost=period (query q) := rfl
  split
  · exact iff_of_false (fun h => u h.2) (by omega)
  simp [Flip.differences,Sequence.size,Sequence.eval,r,
    show t-(command (query q)).cost=2115 ↔ t=period (query q)+2115 by omega,and_comm]

theorem sole (fs : Changes) (q s b : Bool) (t : Nat) :
    trace (boardAt fs.length q s) fs t sensor≠run (boardAt fs.length q b) t sensor ↔
      result fs s≠b ∧ t=report fs.length q+6 := by
  by_cases l : t<elapsed fs.length
  · rw [blind (source _ _ _) (source _ _ _) _ l]
    exact iff_of_false (fun z => z rfl) (by unfold report;omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  have h : ∀d,d∈[command (query q)] → Echo.Audible d := by
    intro d p
    rw [List.mem_singleton.mp p]
    exact Echo.basic _
  rw [suffix,run_add,Flip.finite (cs:=[command (query q)]) (c:=adjust (line fs.length q))
    (runAll (fs:=fs) (source _ _ _)) (actual _ _ _) h u,difference]
  simp only [report,Nat.add_assoc,Nat.add_left_cancel_iff]

theorem detected (fs : Changes) (q s dense : Bool) (t : Nat) :
    Flip.test dense (trace (boardAt fs.length q s) fs) t ↔
      result fs s=q ∧ t=report fs.length q := by
  rw [←launch _ _ _ dense]
  have h (u : Nat) : trace (boardAt fs.length q s) fs u sensor=
      run (boardAt fs.length q (result fs s)) u sensor :=
    Classical.byContradiction (fun e => (sole fs q s _ u).mp e |>.1 rfl)
  simp only [Flip.test,found,h]

end Rule30.TagRelay.Apex.Selvedge.Latch
