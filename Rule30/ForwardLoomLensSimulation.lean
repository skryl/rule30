import Rule30.ForwardLoomLensVeto

/-! All actual commands advance in positive physical time,
including those on the silent infinite branch. -/
namespace Rule30.SparseTag.Ratio.Lens
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open ForwardLoom.Scale (detector)
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular)

variable {n i j : Nat} {b : Bool}

theorem increasing (h : Focus.Path.live program (raw n b) j) (l : i<j) :
    atTime n b i<atTime n b j :=
  Nat.mul_lt_mul_of_pos_left (Focus.Path.earlier (loaded n b) rfl h l) (clock n b).positive

theorem clear (h : Couple.Path target (raw n b) i) {t : Nat} (g : t<atTime n b i) :
    ¬detector.fires (run (start n b) t) := by
  intro d
  have e := (result n b).mp ⟨_,d⟩
  subst b
  have z : i≤index n := Nat.le_of_not_lt fun l => (h _ l).2 (marked _)
  have u : atTime n true i≤(station n).ticks := by
    rw [←onTime]
    rcases Nat.lt_or_eq_of_le z with v|v
    · exact Nat.le_of_lt (increasing (path n).live v)
    rw [v];omega
  exact (station n).before ((station n).source (entry n true)) (by omega) d

inductive Rel : State → Row → Prop where
  | launch (n : Nat) (b : Bool) (i : Nat) (h : Couple.Path target (raw n b) i) :
    Rel (current n b i) (run (start n b) (atTime n b i))

def simulation : Simulation (@CTS.next program) target.marked detector where
  Rel := Rel
  finish := by
    intro s x h z
    cases h with
    | launch n b i p =>
      obtain ⟨t,f⟩ := (result n b).mpr ((source n b).mp ⟨i,z⟩)
      have l : atTime n b i≤t := Nat.le_of_not_lt fun r => clear p r f
      refine ⟨t-atTime n b i,?_⟩
      rwa [←run_add,Nat.add_sub_of_le l]
  advance := by
    intro s x h z
    cases h with
    | launch n b i p =>
      have a : Couple.Path target (raw n b) (i+1) := by
        intro j l
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with r|r
        · exact p j r
        subst j
        refine ⟨?_,z⟩
        cases b
        · exact (perpetual n i).1
        have u : i≤index n := Nat.le_of_not_lt fun d => (p _ d).2 (marked n)
        obtain ⟨_,_,_,g⟩ := existsAt n true u
        exact fun f => List.cons_ne_nil _ _ (g.symm.trans f)
      have d := increasing a.live (by omega : i<i+1)
      refine ⟨atTime n b (i+1)-atTime n b i,by omega,?_,?_⟩
      · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt d)]
        have g := Rel.launch n b (i+1) a
        rw [current,Focus.Path.successor] at g
        exact g
      intro j l
      rw [←run_add]
      exact clear a (by omega)

theorem initialized (n : Nat) (b : Bool) :
    simulation.Rel (CTS.initial program (raw n b)) (code.row (raw n b)) := by
  have a : atTime n b 0=0 := by
    simp [atTime,ageAt,Focus.Path.elapsed,Focus.Path.state,iterateSource,CTS.initial]
  have u := Rel.launch n b 0 (by intro _ h;omega)
  rw [a,run] at u
  rw [encoded]
  exact u

theorem inseparable {L : Bits → Prop} (d : Nat)
    (h : ∀m,2^d∣m+1 → ∀b,L (raw m b) ↔ detector.eventually (code.row (raw m b))) :
    ¬regular L := by
  apply nonregular (2^d) (Nat.two_pow_pos _)
  intro m l u
  rw [h m l,encoded,result]

theorem observer (n : Nat) (b : Bool) :
    let c := clock n b
    detector.eventually c.x ↔ ∃ j,c.RawReport
      (Rotor.Front.Pair.Compass.Queue.Fast.shape program) 3 j 0 := by
  dsimp only
  rw [(actual n b).1,←encoded,detects]
  exact (clock n b).rawObserver (p:=target) (w:=raw n b) (loaded n b) rfl

end Rule30.SparseTag.Ratio.Lens
