import Rule30.CompassGrowthCounterRaceSelectMachine

/-!
The selector, both zero probes, both continuations and the fixed
stationary alarm are on a single launch. A comparison pair starts
every 26 ticks. All intermediate detector ticks are accounted for.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select
open Stop (detector)
open Beacon (Task small large)

def startAt (i : Nat) := if i=0 then 0 else 26*i+4

inductive Rel : State → Row → Prop where
  | first (x y : Nat) (b : Bool) (i : Nat) (a : i≤x) (g : i≤y) :
      Rel (initial (x-i) (y-i) (spin b i)) (run (board x y b) (startAt i))
  | second (x y : Nat) (b : Bool) (i : Nat) (a : i≤x) (g : i<y) :
      Rel (other (x-i) (y-i-1) (spin b (i+1))) (rowX x y b i)
  | chose (x y : Nat) (b : Bool) (l : y≤x) :
      Rel (finish (x-y) (spin b y)) (rowX x y b y)
  | restore (x y : Nat) (b : Bool) (l : x<y) :
      Rel (pay (y-x-1)) (run (board x y b) (clock x+2))
  | growth (s : Task) (z : Row) (h : Beacon.VisitAt 0 s z) : Rel (late s) z

theorem lead (i : Nat) : startAt i<clock i+1 := by
  unfold startAt clock
  split <;> omega

theorem ends (x : Nat) (v : Bool) : Two.stopped program (finish x v) ↔ v=false := by
  cases v with
  | false => exact iff_of_true rfl rfl
  | true => exact iff_of_false (by intro h;cases h) (by decide)

theorem into {x y : Nat} {b : Bool} (h : Continues x y b) (s : Task) :
    Beacon.VisitAt 0 s (run (board x y b) (change (scale x)+Beacon.phase s.fast)) :=
  ⟨_,_,armed h,by unfold Beacon.phase;split <;> decide,run_add _ _ _⟩

def simulation : Two.Realizes program detector where
  Rel := Rel
  finish := by
    intro c z r f
    cases r with
    | growth s z h => exact False.elim (live s f)
    | chose x y b l =>
      have e := (ends _ _).mp f
      refine ⟨due (scale y)-(clock y+1),?_⟩
      rw [rowX,←run_add,Nat.add_sub_of_le (by unfold clock due scale;omega :
        clock y+1≤due (scale y))]
      exact (wins l e).1
    | _ => cases f
  advance := by
    intro c z r f
    cases r with
    | growth s z h =>
      rw [late_step]
      exact ⟨Beacon.lag 0 s,Beacon.progress 0 s,.growth _ _ h.next,fun t _ q => h.quiet ⟨t,q⟩⟩
    | first x y b i a g =>
      obtain ⟨h,k⟩ := chooseY b a g
      rw [←h,k]
      have u := lead i
      refine ⟨clock i+1-startAt i,by omega,?_,?_⟩
      · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt u)]
        by_cases e : i=y
        · subst i
          rw [if_pos rfl]
          exact .chose _ _ _ a
        rw [if_neg e]
        exact .second _ _ _ _ a (by omega)
      intro t ht
      rw [←run_add]
      exact safe (by unfold clock at ht;unfold clock at u;unfold due scale;omega)
    | second x y b i a g =>
      obtain ⟨h,k⟩ := chooseX b a g
      rw [←h,k,rowX]
      by_cases e : i=x
      · subst i
        rw [if_pos rfl]
        refine ⟨1,by decide,?_,?_⟩
        · rw [←run_add];exact .restore _ _ _ g
        intro t ht
        rw [←run_add]
        exact safe (by unfold clock due scale;omega)
      rw [if_neg e]
      refine ⟨3,by decide,?_,?_⟩
      · rw [←run_add,show clock i+1+3=startAt (i+1) by
          rw [startAt,if_neg (by omega)];unfold clock;omega]
        exact .first _ _ _ _ (by omega) (by omega)
      intro t ht
      rw [←run_add]
      exact safe (by unfold clock due scale;omega)
    | chose x y b l =>
      have e : spin b y=true := by
        cases g : spin b y
        · exact False.elim (f ((ends _ _).mpr g))
        rfl
      have a : Continues x y b := .inr e
      rw [e,endY,rowX]
      have u : clock y+1<change (scale x)+5 := by unfold clock change scale;omega
      refine ⟨change (scale x)+5-(clock y+1),by omega,?_,?_⟩
      · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt u)]
        exact .growth _ _ (into a (small (x-y+1)))
      intro t _ q
      rw [←run_add] at q
      exact silent a ⟨_,q⟩
    | restore x y b l =>
      have a : Continues x y b := .inl l
      rw [endX l]
      have u : clock x+2<change (scale x)+9 := by unfold clock change scale;omega
      refine ⟨change (scale x)+9-(clock x+2),by omega,?_,?_⟩
      · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt u)]
        exact .growth _ _ (into a (large (y-x)))
      intro t _ q
      rw [←run_add] at q
      exact silent a ⟨_,q⟩

theorem starts (x y : Nat) (b : Bool) : simulation.Rel (initial x y b) (board x y b) :=
  Rel.first _ _ _ 0 (Nat.zero_le _) (Nat.zero_le _)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select
