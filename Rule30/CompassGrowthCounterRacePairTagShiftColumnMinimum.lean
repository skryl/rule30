import Rule30.CompassGrowthCounterRacePairTagShiftColumnEdit

/-!
Every one of the eight three-sample words occurs on each marked
orbit near the switch. No fixed sliding test of three bits at
site 8 can report anything at all while staying silent on even
one of those continuing computations.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Column

def triple (f : Signal) (t : Nat) := (f t,f (t+1),f (t+2))

variable {n k i : Nat}

theorem strip (h : k≤n) (l : i≤10) :
    signal (extra n k) (changeTick k-9+i)=changeWord .marker (13+i) := by
  have b := marker h
  have p : 93+changeTick k=change (k+1) := (switch_date k).2.trans (switch_date k).1
  have g : 9≤changeTick k := by unfold changeTick opening block;omega
  have e : ∀u,signal (extra n k) u=line (wet n k) (93+u) := by
    intro u;rw [signal,warm_wet h,line,line,column,column,run_add]
  rw [e,changeWord]
  by_cases a : i<9
  · rw [if_pos (by omega),b.pre _ (by omega)]
    congr 1;omega
  rw [if_neg (by omega),show 93+(changeTick k-9+i)=change (k+1)+(13+i-22) by omega]
  exact b.post _ (by omega)

theorem all_triples (h : k≤n) (a b c : Bool) :
    ∃t,changeTick k-9≤t ∧ t<changeTick k ∧ triple (signal (extra n k)) t=(a,b,c) := by
  have e : ∃i : Fin 9,triple (changeWord .marker) (13+i.val)=(a,b,c) := by
    cases a <;> cases b <;> cases c
    · exact ⟨8,by decide +kernel⟩
    · exact ⟨1,by decide +kernel⟩
    · exact ⟨2,by decide +kernel⟩
    · exact ⟨4,by decide +kernel⟩
    · exact ⟨0,by decide +kernel⟩
    · exact ⟨3,by decide +kernel⟩
    · exact ⟨6,by decide +kernel⟩
    exact ⟨5,by decide +kernel⟩
  obtain ⟨i,g⟩ := e
  refine ⟨changeTick k-9+i.val,by omega,by unfold changeTick opening block;omega,?_⟩
  rw [triple,Nat.add_assoc _ _ 1,Nat.add_assoc _ _ 2,strip h (by omega),
    strip h (by omega),strip h (by omega),←Nat.add_assoc,←Nat.add_assoc]
  exact g

theorem minimal (h : k≤n) (p : Bool × Bool × Bool → Prop)
    (safe : ∀t,¬p (triple (signal (extra n k)) t)) :
    ∀f t,¬p (triple f t) := by
  intro f t q
  obtain ⟨j,_,_,a⟩ := all_triples h (f t) (f (t+1)) (f (t+2))
  exact safe j (a.symm ▸ q)

end Column

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
