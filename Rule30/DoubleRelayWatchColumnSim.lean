import Rule30.DoubleRelayWatchColumnSignal

/-!
A literal spatial 000 at sites 1 through 3 is a simulation detector.
The first such hit is also the beginning of the two-zero site-2 test.
-/
namespace Rule30.Two.Feedback.Five.Watch.Window
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column (detects)
open Clock (stage leave)

inductive StateAt (c : Rig) : Config PC → Row → Prop
  | scan {a y r} (fit : a<2^c.w) (ok : y+1≤c.capacity) :
    StateAt c (stage a y r) (c.input a y r)
  | armed {a q} (fit : a<2^c.w) : StateAt c (leave a q) (c.board a q 0)
  | done {a q t} (fit : a<2^c.w) (enough : c.layout.spend≤t)
      (last : q=true → a=0 → t=c.layout.spend) :
    StateAt c (final a q) (run (c.board a q 0) t)

variable {c : Rig} {x : Row} {z : Config PC}

theorem StateAt.finish (h : StateAt c z x) (s : stopped code z) : alarm.eventually x := by
  cases h with
  | @scan a y r => cases r <;> simp [stopped,stage,code] at s
  | @armed a q => cases q <;> simp [stopped,leave,code] at s
  | @done a q t fit enough last =>
    obtain ⟨rfl,rfl⟩ := (accept ..).mp s
    have e := last rfl rfl
    have r := c.response _ 0 true fit (Nat.zero_le _)
    have l : t≤c.date 0 := by
      change t=13*c.w+1 at e
      unfold Rig.date Rig.time lag;omega
    exact (r.after l).ever.mpr rfl

theorem StateAt.advance (h : StateAt c z x) (s : ¬stopped code z) :
    ∃ k : Nat, 0<k ∧ StateAt c (step code z) (run x k) ∧
      ∀ i, i<k → ¬alarm.fires (run x i) := by
  cases h with
  | @scan a y r fit ok =>
    refine ⟨1,by omega,?_,?_⟩
    · cases y with
      | zero =>
        rw [Clock.exit,c.arrival]
        exact .armed fit
      | succ y =>
        rw [Clock.change,c.stepInput]
        exact .scan fit (by omega)
    intro i lt
    exact (c.feedback a y r fit ok).quiet i (by unfold Rig.date Rig.time;omega)
  | @armed a q fit =>
    refine ⟨c.layout.spend,by unfold Layout.spend;omega,?_,?_⟩
    · rw [Clock.takeExit]
      exact .done fit (Nat.le_refl _) (by intros;rfl)
    intro i p
    change i<13*c.w+1 at p
    exact (c.response _ 0 q fit (Nat.zero_le _)).quiet i (by unfold Rig.date Rig.time lag;omega)
  | @done a q t fit enough _ =>
    refine ⟨1,by omega,?_,?_⟩
    · rw [stay,← run_add]
      exact .done fit (by omega) (fun h g => False.elim (s ((accept ..).mpr ⟨h,g⟩)))
    intro i _ g
    rw [←run_add] at g
    have p := (c.response _ 0 q fit (Nat.zero_le _)).ever.mp ⟨_,g⟩
    exact s ((accept ..).mpr (by simpa using p))

def sim : Realizes code alarm where
  Rel z x := ∃ c : Rig, StateAt c z x
  finish := by rintro z x ⟨c,v⟩ e;exact v.finish e
  advance := by
    rintro z x ⟨c,v⟩ e
    obtain ⟨k,p,t,u⟩ := v.advance e
    exact ⟨k,p,⟨c,t⟩,u⟩

theorem init (a y : Nat) (fit : a<2^c.w) (ok : y+1≤c.capacity) :
    sim.Rel (first a y) (c.input a y false) :=
  ⟨c,StateAt.scan (r:=false) fit ok⟩

theorem coupled (a y : Nat) (fit : a<2^c.w) (ok : y+1≤c.capacity) :
    let x := c.input a y false
    (Halts (step code) (stopped code) (first a y) ↔ alarm.eventually x) ∧
    (alarm.eventually x ↔ detects x) ∧ (detects x ↔ y%2=0 ∧ a=0) := by
  have r := c.clock a y fit ok
  exact ⟨sim.correct (init _ _ fit ok),r.ever.trans r.hears.symm,by simpa using r.hears⟩

end Rule30.Two.Feedback.Five.Watch.Window
