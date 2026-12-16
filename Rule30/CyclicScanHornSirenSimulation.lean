import Rule30.CyclicScanHornSirenOnset
import Rule30.CyclicScanHornSirenAlarm

/-! A simulation relation for the original marked program, with one 344,036-tick interval per source symbol. The first 0110 is written during the same interval as the first mark. -/
namespace Rule30.CyclicScan.HornSiren
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
open Rotor.Front.Pair.Compass.Siren (flag Burst)
open Key
open Rotor.Front.Pair.Compass.Siren (after)
set_option Elab.async false

variable {x : Row} {p k : Nat} {b : Bool}

theorem Ready.atPop (g : Ready x (key p) b) (k : Nat) :
    detector.fires (run x (dateAt k)) ↔ send (key p k) b=flag := by
  rw [show dateAt k=readTime k+50100 by unfold readTime dateAt anchor period;omega,
    g.interval _ _ (by decide),and_iff_right rfl]

theorem Ready.first (g : Ready x (key p) true) :
    let t := dateAt (firstPop p)
    detector.fires (run x t) ∧ found x t ∧
      ∀u,u<t → ¬detector.fires (run x u) ∧ ¬found x u := by
  have a : Signal (key p) true (dateAt (firstPop p)) :=
    ⟨_,rfl,(flagged _ _).mpr ⟨earliestKey p,rfl⟩⟩
  refine ⟨(g.alarm _).2.mpr a,(g.alarm _).1.mpr a,?_⟩
  intro u l
  rw [(g.alarm _).2,(g.alarm _).1,and_self]
  rintro ⟨k,rfl,f⟩
  unfold dateAt anchor period at l
  exact noEarlier p k (by omega) ((flagged _ _).mp f).1

theorem Ready.report (g : Ready x (key p) b) :
    detector.eventually x ↔ b=true := by
  cases b
  · exact iff_of_false (fun ⟨t,h⟩ => (g.quiet t).1 h) (by decide)
  exact iff_of_true ⟨_,g.first.1⟩ rfl

def Related (c : CTS.Config original.prog) (x : Row) :=
  ∃ (p : Nat) (b : Bool) (y : Row) (j : Nat),
    Ready y (key p) b ∧ c=after (initialState p b) j ∧ x=run y (readTime (4*j)) ∧
    (b=true → j≤date p)

theorem starts (g : Ready x (key p) b) : Related (initialState p b) x :=
  ⟨p,b,x,0,g,rfl,rfl,fun _ => Nat.zero_le _⟩

def simulation : Simulation (@CTS.next original.prog) original.marked detector where
  Rel := Related
  finish := by
    rintro _ _ ⟨p,b,y,j,g,rfl,rfl,h⟩ done
    have e := (reports p b).mp ⟨j,done⟩
    subst b
    have a : j=date p := Nat.le_antisymm (h rfl)
      (Nat.le_of_not_lt (fun l => (first p).2 _ l done))
    subst j
    refine ⟨50100,?_⟩
    rw [←run_add,show readTime (4*date p)+50100=dateAt (firstPop p) by
      unfold readTime dateAt firstPop anchor period;omega]
    exact g.first.1
  advance := by
    rintro _ _ ⟨p,b,y,j,g,rfl,rfl,h⟩ live
    have l : b=true → j<date p := by
      rintro rfl
      exact Nat.lt_of_le_of_ne (h rfl) (by intro e;subst j;exact live (first p).1)
    refine ⟨344036,by decide,⟨p,b,y,j+1,g,?_,?_,fun e => l e⟩,?_⟩
    · rw [Rotor.Front.Pair.Compass.Siren.add];rfl
    · rw [←run_add,show readTime (4*j)+344036=readTime (4*(j+1)) by unfold readTime period;omega]
    intro r u a
    rw [←run_add] at a
    obtain ⟨k,e,f⟩ := (g.alarm _).2.mp a
    obtain ⟨d,bh⟩ := (flagged _ _).mp f
    have v := l bh
    unfold readTime dateAt anchor period at e
    exact noEarlier p k (by unfold firstPop;omega) d

theorem Ready.correct (g : Ready x (key p) b) :
    Halts CTS.next original.marked (initialState p b) ↔ detector.eventually x :=
  simulation.correct (starts g)

end Rule30.CyclicScan.HornSiren
