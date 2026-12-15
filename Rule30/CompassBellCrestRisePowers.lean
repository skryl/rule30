import Rule30.CompassBellCrestRiseEdit

/-!
At every live comparison, including all those after the final
entry, site 2 is the exact source-pass mark bit. A family of
last entries shows the effect of changing only this site.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
open Pulse (Word)
open Dial (Stream Equal Live Fault test)
open Watched (alarm)
open Watched.Control (First)

variable {w : Word} {d : Nat}

theorem gate (h : Ready w d) :
    run (row w) (400*d+300) 2=true ↔ target.reports (current w d) := by
  by_cases l : d≤w.length.log2
  · exact contact h l
  have e : (table w).length≤d := by rw [sizeTable];omega
  rw [encoded,Dial.exhausted (filled _) (before.mpr h) e]
  exact iff_of_false Bool.false_ne_true ((compare h).mp
    (Classical.byContradiction (fun v => Nat.not_lt_of_le e (Dial.inside v))))

theorem reversal (h : Ready w d) (m : w.length=2^d) :
    let x := run (row w) (400*d+300)
    ¬alarm.eventually (Dial.set x false) ∧ First (Dial.set x true) 1 := by
  rw [encoded]
  exact Dial.diagnostic (before.mpr h) (by rw [sizeTable,m,Nat.log2_two_pow]) _

def up (d : Nat) : Word := List.replicate (2^d) true
def level (d : Nat) := pair (2^d) (2^d)

theorem rising (d : Nat) :
    (up d).length=2^d ∧ FirstPass (up d) d ∧ First (row (up d)) (400*d+301) := by
  have h : FirstPass (up d) d := late (by simp [up,List.count_replicate])
  exact ⟨List.length_replicate,h,signal h⟩

theorem flat (d : Nat) :
    (level d).length=2^(d+1) ∧
      (∀ i, Ready (level d) i ∧ 3*(2^i*2^(d+1))+6≤(Plan.erase (current (level d) i).cells).length) ∧
      ¬alarm.eventually (row (level d)) := by
  have e : (level d).count true=(level d).count false :=
    (counts _ _).1.trans (counts _ _).2.symm
  have a : (level d).length=2^(d+1) := by rw [level,sizePair,Nat.pow_succ];omega
  refine ⟨a,fun i => ⟨(quiet e i).1,?_⟩,(quiet e 0).2.2.2⟩
  rw [←a]
  exact (quiet e i).2.2.1

theorem twoWays (d : Nat) :
    let u := run (row (up (d+1))) (400*(d+1)+300)
    let v := run (row (level d)) (400*(d+1)+300)
    u 2=true ∧ v 2=false ∧
      ¬alarm.eventually (Dial.set u false) ∧ First (Dial.set v true) 1 := by
  have a := rising (d+1)
  have b := flat d
  have g := (b.2.1 (d+1)).1
  refine ⟨(gate a.2.1.1).mpr a.2.1.2,?_,(reversal a.2.1.1 a.1).1,(reversal g b.1).2⟩
  apply Bool.eq_false_iff.mpr
  intro f
  exact b.2.2 ⟨_,(signal (w:=level d) (d:=d+1) ⟨g,(gate g).mp f⟩).1⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
