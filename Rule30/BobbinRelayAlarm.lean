import Rule30.BobbinRelayLayout

/-!
A stationary oscillator keeps testing the input stream. The first
request suppresses two successive highs and gives two certified
reports. Every earlier tick misses both the horizontal and the
single-column detectors, including windows crossing strip boundaries.
The all-zero stream keeps the original oscillator forever.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Ivy.Fifo (Word)
open Lanes (timed arrival)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 750000

def date (k : Nat) := arrival k + 75806
def Due (w : Word) (k t : Nat) :=
  letter w k=true ∧ (t=date k ∨ t=date k+period)

variable {j : Int} {w : Word} {t k : Nat}

theorem tick (k : Nat) : date k=140039+208611*k := by unfold date arrival period;omega

theorem localRow (g : Clear w k) (h : edge (k+1)<j-↑t) :
    run (row w) t j=run (template (letter w k) k) t j := by
  apply light_cone
  intro i l _
  exact cutoff g (by omega)

theorem window (g : Clear w k) (h : t≤date k+period) :
    (detector.fires (run (row w) t) ↔ detector.fires (run (template (letter w k) k) t)) ∧
    (found (row w) t ↔ found (template (letter w k) k) t) := by
  have b := tick k
  unfold period at h
  constructor
  · rw [fires,fires]
    exact forall_congr' fun i => imp_congr_right fun l =>
      imp_congr_right fun u => by rw [localRow g (by rw [address];omega)]
  rw [found,found]
  exact forall_congr' fun i => imp_congr_right fun l => by
    rw [localRow g (by rw [address];unfold sensor;omega)]

theorem report (g : Clear w k) (h : t≤date k+period) :
    (detector.fires (run (row w) t) ↔ Due w k t) ∧ (found (row w) t ↔ Due w k t) := by
  obtain ⟨a,b⟩ := window g h
  rw [a,b,Due]
  cases letter w k
  · have z := Tag.baseReady.clock t
    exact ⟨iff_of_false z.2.2 (by simp),iff_of_false z.2.1 (by simp)⟩
  have e : found (timed k) t ↔ detector.fires (run (timed k) t) := by
    rw [(Lanes.prepared k).vertical,(Lanes.prepared k).spatial]
  change (detector.fires (run (timed k) t) ↔ _) ∧ (found (timed k) t ↔ _)
  rw [e,Lanes.exactDate,and_self,and_iff_right rfl]
  constructor
  · rintro ⟨z,f⟩
    unfold date period at *
    omega
  rintro (z|z)
  · exact ⟨0,z⟩
  exact ⟨1,z⟩

theorem rhythm (g : Clear w k) {i : Nat} (l : i≤3*k+3) :
    run (row w) (mark i) sensor=false ↔ letter w k=true ∧ 3*k+2≤i := by
  rw [localRow g (by rw [address];unfold sensor mark period;omega)]
  cases letter w k
  · change run Tag.base _ _=false ↔ _
    rw [Tag.baseReady.pulse,decide_eq_true (never _ _)]
    simp
  change run (timed k) _ _=false ↔ _
  rw [(Lanes.prepared k).pulse]
  simp [testThreshold]

theorem first (g : First w k) :
    detector.fires (run (row w) (date k)) ∧
    (∀ t<date k,¬detector.fires (run (row w) t)) ∧
    found (row w) (date k) ∧ (∀ t<date k,¬found (row w) t) ∧
    detector.fires (run (row w) (date k+period)) ∧ found (row w) (date k+period) := by
  have a := report g.1 (t:=date k) (by omega)
  have b := report g.1 (Nat.le_refl _)
  have d : Due w k (date k) := ⟨g.2,.inl rfl⟩
  have e : Due w k (date k+period) := ⟨g.2,.inr rfl⟩
  refine ⟨a.1.mpr d,?_,a.2.mpr d,?_,b.1.mpr e,b.2.mpr e⟩
  · intro t l z
    have := ((report g.1 (t:=t) (by omega)).1.mp z).2
    omega
  intro t l z
  have := ((report g.1 (t:=t) (by omega)).2.mp z).2
  omega

theorem choose (h : true∈w) : ∃ k, First w k := by
  obtain ⟨j,e⟩ := List.mem_iff_getElem?.mp h
  have q : letter w j=true := by rw [letter,e];rfl
  clear e
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases u : ∃i<j,letter w i=true
    · obtain ⟨i,l,p⟩ := u
      exact ih _ l p
    exact ⟨j,fun i l => Bool.eq_false_iff.mpr (fun p => u ⟨i,l,p⟩),q⟩

theorem quiet (h : true∉w) (t : Nat) :
    run (row w) (t+period) sensor=run (row w) t sensor ∧
    ¬found (row w) t ∧ ¬detector.fires (run (row w) t) := by
  have g (i : Nat) : letter w i=false := by
    rw [letter]
    cases e : w[i]? with
    | none => rfl
    | some b =>
      cases b
      · rfl
      exact False.elim (h (List.mem_iff_getElem?.mpr ⟨i,e⟩))
  rw [silentRow g]
  exact Tag.baseReady.clock _

theorem answer (w : Word) :
    (detector.eventually (row w) ↔ true∈w) ∧ ((∃ t,found (row w) t) ↔ true∈w) := by
  by_cases h : true∈w
  · obtain ⟨k,g⟩ := choose h
    exact ⟨iff_of_true ⟨_,(first g).1⟩ h,iff_of_true ⟨_,(first g).2.2.1⟩ h⟩
  exact ⟨iff_of_false (fun ⟨t,z⟩ => (quiet h t).2.2 z) h,
    iff_of_false (fun ⟨t,z⟩ => (quiet h t).2.1 z) h⟩

end Rule30.ForwardLoom.Bobbin.Relay
