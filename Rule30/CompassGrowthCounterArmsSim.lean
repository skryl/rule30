import Rule30.CompassGrowthCounterArmsAlarm

/-! The all-time fixed detector simulation for both input labels. -/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms
open Stop (detector)

variable {k : Nat} (p : Program k)

def Rel (s : State k) (z : Row) := ∃ m b i,
  s=state p m b i ∧ z=run (row p m b) i ∧ (s.pc=none → i≤count k m)

theorem before (h : Valid p) (m : Money) (b : Bool) {i : Nat} (a : (state p m b i).pc≠none)
    (g : Halts (Two.step (machine p)) (Two.stopped (machine p)) (candidate p m 0 b)) :
    i<count k m := by
  have s := (launch p m b h).toStart
  have d := (s.endpoint b).mpr ((s.complete b).mp g)
  exact Nat.lt_of_not_ge (fun u => a (rests (Nat.zero_le _) u d))

def simulation (h : Valid p) : Two.Realizes (machine p) detector where
  Rel := Rel p
  finish := by
    rintro _ _ ⟨m,b,t,rfl,rfl,d⟩ g
    have a := d ((stopped p _).mp g)
    have f : t≤209*count k m+26 := by omega
    exact ⟨209*count k m+26-t,by
      rw [←run_add,Nat.add_sub_of_le f]
      exact ((launch p m b h).alarm ⟨t,g⟩).1⟩
  advance := by
    rintro _ _ ⟨m,b,t,rfl,rfl,_⟩ g
    have l : (state p m b t).pc≠none := (not_congr (stopped p _)).mp g
    refine ⟨1,by decide,?_,?_⟩
    · have u : state p m b (t+1)=Two.step (machine p) (state p m b t) :=
        path_step (Nat.zero_le _)
      rw [←u,←run_add]
      exact ⟨m,b,t+1,rfl,rfl,fun e =>
        before p h m b l ⟨t+1,(stopped p _).mpr e⟩⟩
    intro j hj r
    rw [←run_add] at r
    have e := (launch p m b h).equivalent.mpr ⟨_,r⟩
    have d := before p h m b l e
    exact Line.quiet (stream p m) (count k m) b (by omega : t+j≤_) r

theorem initial (h : Valid p) (m : Money) (b : Bool) :
    (simulation p h).Rel (incoming m k b) (row p m b) :=
  ⟨m,b,0,rfl,rfl,fun _ => Nat.zero_le _⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms
