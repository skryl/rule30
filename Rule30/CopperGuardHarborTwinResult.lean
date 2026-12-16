import Rule30.CopperGuardHarborTwinProgram
import Rule30.CopperGuardHarborResult
/-! Every branch starts by running an actual input for 2,560
ordinary ticks. At the fifth return the actual C bit is b. The
optional single-cell diagnostic replaces C by c and nothing else.
The same one-site detector is checked over the entire history. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}

open Quick.Decade (row round)
namespace Twin

open Rotor.Front.Pair.Compass.Four
open Counter (key)
open Trial (Mounted)

open Trial (mark earliest)

theorem previous (b : Bool) : Misses (start b) 256 := by
  intro i l
  rw [start,code (survived b).1]
  exact (scanned (survived b).2).1 i l

theorem intact (b : Bool) (l : t≤2560) : ¬Pair (start b) 1 t := by
  have a : Boot (start b) := load (survived b).1
  have m := a.report (t/10) (t%10) (by omega)
  rw [show 10*(t/10)+t%10=t by omega] at m
  intro e
  have v := m.mp e
  by_cases u : t<2560
  · exact (length _).mp (Nat.lt_of_le_of_lt v (by omega)) (previous b _ (by omega))
  have := lower (gate (start b) (t/10))
  omega

def history (b c : Bool) (t : Nat) :=
  if t<2560 then run (start b) t 1 else run (branch b c) (t-2560) 1

theorem unedited (b : Bool) (t : Nat) : history b b t=run (start b) t 1 := by
  rw [history,ordinary]
  split
  · rfl
  rw [←run_add,show 2560+(t-2560)=t by omega]

theorem prior (b c : Bool) (l : t≤2560) :
    history b c t=run (start b) t 1 := by
  by_cases e : t<2560
  · exact if_pos e
  rw [history,if_neg e,show t=2560 by omega,Nat.sub_self,run,written,if_neg (by decide)]

theorem clean (b c : Bool) (l : t≤2560) : ¬mark (history b c) t := by
  rintro ⟨u,p,q⟩
  rw [prior b c (by omega)] at p
  rw [prior b c l] at q
  exact intact b l ⟨u,p,q⟩

theorem after (b c : Bool) (t : Nat) :
    mark (history b c) (2560+t) ↔ Pair (branch b c) 1 t := by
  by_cases v : t=0
  · subst t
    exact iff_of_false (clean _ _ (by decide)) (fun g => by have := g.1;omega)
  rw [mark,history,history,if_neg (by omega),if_neg (by omega),
    show 2560+t-1-2560=t-1 by omega,show 2560+t-2560=t by omega,Pair]
  exact and_congr (by omega) Iff.rfl

theorem first (b c : Bool) (t : Nat) :
    earliest (history b c) t ↔ c=true ∧ t=10*rounds b c+6 := by
  have r : 256≤rounds b c := by unfold rounds;repeat' first | omega | split
  constructor
  · intro h
    have l : 2560<t := Nat.lt_of_not_ge (fun q => clean b c q h.1)
    have u : FirstPair (branch b c) 1 (t-2560) := by
      refine ⟨(after b c _).mp ?_,?_⟩
      · rw [show 2560+(t-2560)=t by omega];exact h.1
      intro i y m
      exact h.2 (2560+i) (by omega) ((after b c _).mpr m)
    have q := ((destinations b c).exact.2 _).mp u
    exact ⟨q.1,by have := q.2;omega⟩
  rintro ⟨u,e⟩
  have h := ((destinations b c).exact.2 _).mpr ⟨u,rfl⟩
  rw [show t=2560+(10*(rounds b c-256)+6) by omega]
  refine ⟨(after b c _).mpr h.1,?_⟩
  intro i l q
  by_cases w : i≤2560
  · exact clean b c w q
  apply h.2 (i-2560) (by omega)
  apply (after b c _).mp
  rwa [show 2560+(i-2560)=i by omega]

theorem reports (b c : Bool) :
    (∃t,mark (history b c) t) ↔ c=true := by
  constructor
  · rintro ⟨i,l⟩
    have w : 2560<i := Nat.lt_of_not_ge fun e => clean b c e l
    cases c
    · have q := (destinations b false).silent
      apply False.elim
      apply q (i-2560)
      apply (after b false _).mp
      rwa [show 2560+(i-2560)=i by omega]
    rfl
  intro u
  exact ⟨_,((first b c _).mpr ⟨u,rfl⟩).1⟩

theorem autonomous (b : Bool) :
    (∃t,Pair (start b) 1 t) ↔ b=true := by
  simpa only [mark,unedited,Pair] using reports b b

theorem date (b : Bool) (t : Nat) :
    FirstPair (start b) 1 t ↔ b=true ∧ t=16566 := by
  simpa only [earliest,mark,unedited,FirstPair,Pair,rounds,if_pos rfl] using first b b t

theorem causal (b : Bool) :
    (∃t,Pair (start b) 1 t) ↔ ¬∃t,mark (history b (!b)) t := by
  rw [autonomous,reports]
  cases b <;> decide

theorem absorbed (b : Bool) : Seal (run (branch b false) (10*(rounds b false-256))) :=
  (destinations b false).seal


end Twin

end Rule30.Copper.GuardHarbor
