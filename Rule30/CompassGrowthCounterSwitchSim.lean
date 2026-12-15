import Rule30.CompassGrowthCounterSwitchWire

/-!
A literal fixed-detector simulation on all input registers and
either initial PC. The induction includes every off-cycle tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Switch
open Stop (detector)

variable {k : Nat} (p : Program k)

def Rel (c : State k) (z : Row) := ∃ m b t,
  c=state p m b t ∧ z=run (row p m b) t ∧ (c.pc=none → t≤count k m)

theorem before (m : Money) (b : Bool) {t : Nat} (a : (state p m b t).pc≠none)
    (h : Halts (Two.step (machine p)) (Two.stopped (machine p)) (start m b k)) :
    t<count k m := by
  have c := (endpoint p m b).mpr ((complete p m b).mp h)
  induction t with
  | zero => unfold count;omega
  | succ t ih =>
    have l := ih (fun e => a ((failure p m b t).mpr (.inl e)))
    by_cases e : t+1=count k m
    · rw [e] at a;contradiction
    omega

def simulation : Two.Realizes (machine p) detector where
  Rel := Rel p
  finish := by
    rintro _ _ ⟨m,b,t,rfl,rfl,d⟩ g
    have h := d ((stopped p _).mp g)
    have a : t≤209*count k m+26 := by omega
    exact ⟨209*count k m+26-t,by
      rw [←run_add,Nat.add_sub_of_le a]
      exact (alarm p m b ⟨t,g⟩).1⟩
  advance := by
    rintro _ _ ⟨m,b,t,rfl,rfl,_⟩ g
    have l : (state p m b t).pc≠none := (not_congr (stopped p _)).mp g
    refine ⟨1,by decide,?_,?_⟩
    · rw [←successor,←run_add]
      exact ⟨m,b,t+1,rfl,rfl,fun e =>
        before p m b l ⟨t+1,(stopped p _).mpr e⟩⟩
    intro j hj r
    rw [←run_add] at r
    have e := (equivalent p m b).mpr ⟨_,r⟩
    have d := before p m b l e
    exact Line.quiet (stream p m) (count k m) b (by omega : t+j≤_) r

theorem initial (m : Money) (b : Bool) :
    (simulation p).Rel (start m b k) (row p m b) :=
  ⟨m,b,0,rfl,rfl,fun _ => Nat.zero_le _⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Switch
