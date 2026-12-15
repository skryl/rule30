import Rule30.CompassGrowthCounterRacePairTagStep

/-!
The source table and the fixed four-cell event on the same row.
Only the first transition includes the nine preparation ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
open Stop (detector)

def simulation : Simulation (@CTS.next program) CTS.halted detector where
  Rel c z := ∃d,d≤9 ∧ At c (run z d) ∧ Quiet z d
  finish := by
    rintro c z ⟨d,_,a,_⟩ h
    obtain ⟨i,p⟩ := a.finish h
    exact ⟨d+i,by rwa [run_add]⟩
  advance := by
    rintro c z ⟨d,_,a,u⟩ h
    obtain ⟨r,v⟩ := a.advance h
    have p : 0<duration c := by unfold duration;split <;> decide
    refine ⟨d+duration c,by omega,⟨0,by decide,?_,fun _ h => False.elim (by omega)⟩,?_⟩
    · rw [run_add,run]
      exact r
    intro j e
    by_cases l : j<d
    · exact u j l
    rw [show j=d+(j-d) by omega,run_add]
    exact v _ (by omega)

theorem installed (n : Nat) (k : Kind) :
    simulation.Rel (CTS.initial program (input n k)) (seed n k) :=
  ⟨9,by decide,begin_at n k,fun _ l => silent n k (by rw [turn_start];omega)⟩

theorem correct (n : Nat) (k : Kind) :
    Halts CTS.next CTS.halted (CTS.initial program (input n k)) ↔ detector.eventually (seed n k) :=
  simulation.correct (installed n k)

theorem signal (n : Nat) (k : Kind) : detector.eventually (seed n k) ↔ k≠some true := by
  rcases k with _|(_|_)
  · exact iff_of_true ⟨_,(Stop.fires _).mpr (short_first n).1⟩ (by decide)
  · exact iff_of_true ⟨_,(Stop.fires _).mpr (long_first n).1⟩ (by decide)
  exact iff_of_false (no_hit n) (by simp)

theorem temporal (n : Nat) (k : Kind) : (∃t,flash (seed n k) t) ↔ k≠some true := by
  rcases k with _|(_|_)
  · exact iff_of_true ⟨_,(short_report n).1⟩ (by decide)
  · exact iff_of_true ⟨_,(long_report n).1⟩ (by decide)
  exact iff_of_false (fun ⟨t,h⟩ => no_flash _ t h) (by simp)

def after (c : State) := iterateSource CTS.next c
def source (n : Nat) (k : Kind) := after (CTS.initial program (input n k))

theorem plus (c : State) (m j : Nat) : after c (m+j)=after (after c m) j := by
  unfold after
  induction m generalizing c with
  | zero => rw [Nat.zero_add,iterateSource]
  | succ m ih => rw [Nat.succ_add,iterateSource,iterateSource,ih]

theorem next (c : State) (m : Nat) : after c (m+1)=CTS.next (after c m) := plus c m 1

theorem pop (w : Tape) :
    after (state 0 (false::true::false::w)) 3=state 0 w := by
  change CTS.next (state 2 (false::(w++[])))=_
  rw [List.append_nil]
  simp [CTS.next,state,program]

theorem entered (w : Tape) (r : Nat) :
    after (state 0 (pad r w)) (3*r)=state 0 w := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Nat.mul_succ,pad,Nat.add_comm,plus,pop,ih]

theorem final_part (n : Nat) (k : Kind) :
    source n k (3*loops n)=state 0 (tail k) :=
  entered (tail k) _

theorem cycles (n j : Nat) :
    let s := source n (some true)
    let q := 3*loops n+3*j
    s q=state 0 [true,true] ∧ s (q+1)=state 1 [true,true] ∧ s (q+2)=state 2 [true] := by
  have a : source n (some true) (3*loops n+3*j)=state 0 [true,true] := by
    rw [source,plus]
    have f := final_part n (some true)
    rw [source] at f
    rw [f]
    change after (state 0 [true,true]) (3*j)=_
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ,plus,ih];rfl
  dsimp only [source] at *
  rw [next _ (3*loops n+3*j),show 3*loops n+3*j+2=3*loops n+3*j+1+1 by omega,
    next _ (3*loops n+3*j+1),next _ (3*loops n+3*j),a]
  exact ⟨rfl,rfl,rfl⟩

theorem consumed (n : Nat) :
    let s := source n (some false)
    let q := 3*loops n
    s q=state 0 [true] ∧ s (q+1)=state 1 [true] ∧ CTS.halted (s (q+2)) ∧
      CTS.halted (source n none (q+1)) := by
  have g := final_part n (some false)
  have u := final_part n none
  dsimp only [source] at *
  rw [show 3*loops n+2=3*loops n+1+1 by omega,next _ (3*loops n+1),next,next,g,u]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem earlier_alive {c : State} {i m : Nat} (h : i≤m)
    (a : ¬CTS.halted (after c m)) : ¬CTS.halted (after c i) := by
  intro p
  apply a
  clear a
  induction h with
  | refl => exact p
  | step _ ih =>
    unfold CTS.halted at ih
    rw [next,CTS.halted,CTS.next,ih]
    exact ih

theorem earliest (n : Nat) :
    (∀i<3*loops n+1,¬CTS.halted (source n none i)) ∧
    (∀i<3*loops n+2,¬CTS.halted (source n (some false) i)) := by
  constructor
  · intro i h
    apply earlier_alive (m:=3*loops n) (by omega)
    change ¬CTS.halted (source n none _)
    rw [final_part]
    exact List.cons_ne_nil _ _
  intro i h
  apply earlier_alive (m:=3*loops n+1) (by omega)
  change ¬CTS.halted (source n (some false) _)
  rw [(consumed n).2.1]
  exact List.cons_ne_nil _ _

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
