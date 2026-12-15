import Rule30.DoubleRelayWatchClock

/-!
One tick per Y instruction, a positive reporting interval for the
selected X step, then a silent loop forever or one eventual hit.
-/
namespace Rule30.Two.Feedback.Five.Watch.Clock
open Layout

inductive StateAt (c : Layout) : Config PC → Row → Prop
  | scan {a y r} (fit : a<2^c.width) (ok : y+1≤c.capacity) :
    StateAt c (stage a y r) (input c a y r)
  | armed {a q} (fit : a<2^c.width) : StateAt c (leave a q) (c.board a q 0)
  | done {a q t} (fit : a<2^c.width) (enough : c.spend≤t)
      (last : q=true → a=0 → t=c.spend) :
    StateAt c (final a q) (run (c.board a q 0) t)

variable {c : Layout} {x : Row} {z : Config PC}

theorem StateAt.finish (h : StateAt c z x) (s : stopped code z) : detector.eventually x := by
  cases h with
  | @scan a y r => cases r <;> simp [stopped,stage,code] at s
  | @armed a q => cases q <;> simp [stopped,leave,code] at s
  | done f e p => exact (Layout.Live.done f e p).finish s

theorem StateAt.advance (h : StateAt c z x) (speed : c.beat=1) (s : ¬stopped code z) :
    ∃ k : Nat, 0<k ∧ StateAt c (step code z) (run x k) ∧
      ∀ i, i<k → ¬detector.fires (run x i) := by
  cases h with
  | @scan a y r fit ok =>
    refine ⟨1,by omega,?_,?_⟩
    · cases y with
      | zero =>
        rw [exit,arrival _ _ speed]
        exact .armed fit
      | succ y =>
        rw [change,stepInput _ _ _ speed]
        exact .scan fit (by omega)
    intro i lt g
    have t := ((clock a y r speed fit ok i).mp g).1
    unfold Layout.date at t;omega
  | @armed a q fit =>
    refine ⟨c.spend,by unfold spend;omega,?_,?_⟩
    · rw [Clock.takeExit]
      exact .done fit (Nat.le_refl _) (by intros;rfl)
    intro i p w
    have g := ((c.pulse q fit 0 (Nat.zero_le _) i).mp w).1
    unfold spend at p
    unfold Layout.date at g
    omega
  | @done a q t fit enough _ =>
    refine ⟨1,by omega,?_,?_⟩
    · rw [stay,← run_add]
      exact .done fit (by omega) (fun h g => False.elim (s ((accept ..).mpr ⟨h,g⟩)))
    intro i _ g
    rw [← run_add] at g
    exact s ((accept ..).mpr (((c.pulse q fit 0 (Nat.zero_le _) _).mp g).2))

def sim : Realizes code detector where
  Rel z x := ∃ c : Layout, c.beat=1 ∧ StateAt c z x
  finish := by rintro z x ⟨c,_,v⟩ e;exact v.finish e
  advance := by
    rintro z x ⟨c,speed,v⟩ e
    obtain ⟨k,p,t,u⟩ := v.advance speed e
    exact ⟨k,p,⟨c,speed,t⟩,u⟩

theorem init (a y : Nat) (speed : c.beat=1) (fit : a<2^c.width) (ok : y+1≤c.capacity) :
    sim.Rel (first a y) (input c a y false) := ⟨c,speed,StateAt.scan (r:=false) fit ok⟩

theorem proceed (a y : Nat) (speed : c.beat=1) (fit : a<2^c.width) (ok : y+1≤c.capacity)
    (i : Nat) (p : i≤y) :
    StateAt c (stage a (y-i) (Layout.flip false i)) (run (input c a y false) i) := by
  rw [reach _ _ _ speed _ p]
  exact .scan fit (by omega)

theorem edits (a y : Nat) (speed : c.beat=1) (fit : a<2^c.width) (w : 0<c.width)
    (ok : y+1≤c.capacity) :
    let v := run (input c a y false) y
    let e := Recurrent.toggle v (c.station-1)
    let r := Layout.flip false y
    StateAt c (stage a 0 r) v ∧ StateAt c (stage a 0 (!r)) e ∧
    run v 1=c.board a (!r) 0 ∧ run e 1=c.board a r 0 ∧
    (detector.eventually e ↔ r=true ∧ a=0) := by
  simp only [reach _ _ _ speed _ (Nat.le_refl _),Nat.sub_self,Clock.switch _ _ speed w,
    arrival _ _ speed,Bool.not_not]
  have v := clock a 0 (!Layout.flip false y) speed fit (by omega)
  have h : detector.eventually (input c a 0 (!Layout.flip false y)) ↔
      Layout.flip false y=true ∧ a=0 := by
    simp [Detector.eventually,v,show Layout.flip (!Layout.flip false y) 0=(!Layout.flip false y) by rfl]
  exact ⟨.scan fit (by omega),.scan fit (by omega),True.intro,True.intro,h⟩

end Rule30.Two.Feedback.Five.Watch.Clock
