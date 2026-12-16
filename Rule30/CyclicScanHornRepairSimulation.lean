import Rule30.CyclicScanHornRepairOriginal

/-! One Rule 30 simulation step has 344,036 ticks per original read. A genuine marked read of a generated one is the first report, with no earlier alarm or clock input. -/
namespace Rule30.CyclicScan.HornRepair
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine hiding yes blank
open Rotor.Front.Pair.Compass.Siren (flag Burst)
open Key Mode Edit Test
set_option Elab.async false

open Rotor.Front.Pair.Compass.Siren (after)

variable {x : Row} {p : Nat} {b : Bool}

theorem noEarlier (p k : Nat) (h : k<firstPop p) : key p k≠fire := by
  rw [key]
  split
  · decide
  rw [if_neg (by omega),if_neg (by omega)]
  decide

theorem Ready.cleanAlarms (g : Ready x p b) (t : Nat) :
    (detector.fires (run x t) ↔ Signal p (clean b) t) ∧
      (found x t ↔ Signal p (clean b) t) :=
  ⟨horizontal (s:=clean b) g t,vertical (s:=clean b) g t⟩

theorem Ready.first (g : Ready x p true) :
    let t := dateAt (firstPop p)
    detector.fires (run x t) ∧ found x t ∧
      ∀u,u<t → ¬detector.fires (run x u) ∧ ¬found x u := by
  have a : Signal p (clean true) (dateAt (firstPop p)) :=
    ⟨_,rfl,(cleanFlag _ _).mpr (cuts p nick).1⟩
  refine ⟨(g.cleanAlarms _).1.mpr a,(g.cleanAlarms _).2.mpr a,?_⟩
  intro u l
  change ¬detector.fires (picture x p (clean true) u) ∧ ¬Vertical x p (clean true) u
  rw [horizontal (s:=clean true) g,vertical (s:=clean true) g,and_self]
  rintro ⟨k,rfl,f⟩
  unfold dateAt anchor period at l
  exact noEarlier p k (by omega) ((cleanFlag _ _).mp f)

theorem Ready.quiet (g : Ready x p false) (t : Nat) :
    ¬detector.fires (run x t) ∧ ¬found x t := by
  change ¬detector.fires (picture x p (clean false) t) ∧ ¬Vertical x p (clean false) t
  rw [horizontal (s:=clean false) g,vertical (s:=clean false) g,and_self]
  rintro ⟨k,_,h⟩
  exact quietPush _ _ h

def Related (c : CTS.Config original.prog) (x : Row) :=
  ∃ (p : Nat) (b : Bool) (y : Row) (j : Nat),
    Ready y p b ∧ c=after (initialState p b) j ∧ x=run y (readTime (4*j)) ∧
    (b=true → j≤date p)

theorem starts (g : Ready x p b) : Related (initialState p b) x :=
  ⟨p,b,x,0,g,rfl,rfl,fun _ => Nat.zero_le _⟩

def simulation : Simulation (@CTS.next original.prog) original.marked detector where
  Rel := Related
  finish := by
    rintro _ _ ⟨p,b,y,j,g,rfl,rfl,h⟩ done
    have e := (reports p b).mp ⟨j,done⟩
    subst b
    have a : j=date p := Nat.le_antisymm (h rfl)
      (Nat.le_of_not_lt (fun l => (sourceFirst p).2 _ l done))
    subst j
    refine ⟨50100,?_⟩
    rw [←run_add,show readTime (4*date p)+50100=dateAt (firstPop p) by
      unfold readTime dateAt firstPop anchor period;omega]
    exact g.first.1
  advance := by
    rintro _ _ ⟨p,b,y,j,g,rfl,rfl,h⟩ live
    have l : b=true → j<date p := by
      rintro rfl
      exact Nat.lt_of_le_of_ne (h rfl) (by intro e;subst j;exact live (sourceFirst p).1)
    refine ⟨344036,by decide,⟨p,b,y,j+1,g,?_,?_,fun e => l e⟩,?_⟩
    · rw [Rotor.Front.Pair.Compass.Siren.add];rfl
    · rw [←run_add,show readTime (4*j)+344036=readTime (4*(j+1)) by unfold readTime period;omega]
    intro r u a
    rw [←run_add] at a
    obtain ⟨k,e,f⟩ := (g.cleanAlarms _).1.mp a
    have bh : b=true := by cases b <;> first | rfl | exact False.elim (quietPush _ _ f)
    have d : key p k=fire := by rw [bh] at f;exact (cleanFlag _ _).mp f
    have v := l bh
    unfold readTime dateAt anchor period at e
    exact noEarlier p k (by unfold firstPop;omega) d

theorem Ready.correct (g : Ready x p b) :
    Halts CTS.next original.marked (initialState p b) ↔ detector.eventually x :=
  simulation.correct (starts g)

end Rule30.CyclicScan.HornRepair
