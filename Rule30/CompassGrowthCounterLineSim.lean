import Rule30.CompassGrowthCounterLinePhysical

/-!
Every nonhalting source step takes one tick. A halted source may
stop before the end of the prepared line. The remaining guards
retain its verdict, with silence throughout the preceding run.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Latch
open Stop (detector)

variable {k : Nat} (p : Program k)

def Rel (c : State k) (z : Row) := ∃ m t,
  c=state p m t ∧ z=run (row p m) t ∧ (c.pc=none → t≤limit k m)

theorem bound_step (m : Money) {t : Nat} (a : (state p m t).pc≠none)
    (h : (state p m (t+1)).pc=none) : t+1≤limit k m := by
  have b := (complete p m).mp ⟨t+1,(stopped p _).mpr h⟩
  obtain ⟨i,l,e⟩ := (exactly p m _).mp b
  by_cases u : i<t
  · exact False.elim (a ((exactly p m t).mpr ⟨_,u,e⟩))
  omega

def simulation : Two.Realizes (machine p) detector where
  Rel := Rel p
  finish := by
    rintro _ _ ⟨m,t,rfl,rfl,d⟩ g
    have h := d ((stopped p _).mp g)
    have a : t≤209*limit k m+26 := by omega
    exact ⟨209*limit k m+26-t,by
      rw [←run_add,Nat.add_sub_of_le a]
      exact (alarm p m ⟨t,g⟩).1⟩
  advance := by
    rintro _ _ ⟨m,t,rfl,rfl,_⟩ g
    have l : (state p m t).pc≠none := (not_congr (stopped p _)).mp g
    refine ⟨1,by decide,?_,?_⟩
    · rw [←successor,←run_add]
      exact ⟨m,t+1,rfl,rfl,bound_step p m l⟩
    intro j hj r
    rw [←run_add] at r
    have e := (equivalent p m).mpr ⟨_,r⟩
    have d := (complete p m).mp e
    obtain ⟨i,z,b⟩ := (exactly p m _).mp d
    have f : t≤i := Nat.le_of_not_gt fun u => l ((exactly p m t).mpr ⟨i,u,b⟩)
    exact Line.quiet (stream p m) (limit k m) true (by omega : t+j≤_) r

theorem initial (m : Money) : (simulation p).Rel (start k m) (row p m) :=
  ⟨m,0,rfl,rfl,fun _ => Nat.zero_le _⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Latch
