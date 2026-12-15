import Rule30.CanalAncestryExact
import Rule30.CouplerBit
import Rule30.ForwardLoomFunnel
import Rule30.WatchHeadCanalMeterLock

/-! A forward-sufficient sender need not have a quiet prehistory at
the very same station. These bounds concern only that hypothesis. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry
open Packet
variable {x : Row} {b : Int} {p t q k m v : Nat}

theorem phaseUnique (a : Lower x b p) (d : Lower x b q) : p%13=q%13 := by
  have check : ∀ i j : Fin 13,
      (∀ h : Fin 6, ground i.val h.val=ground j.val h.val) → i=j := by decide +kernel
  apply congrArg Fin.val (check ⟨p%13,by omega⟩ ⟨q%13,by omega⟩ ?_)
  intro h
  simpa only [ground,field,Nat.mod_mod] using (a h.val).symm.trans (d h.val)

theorem lastTicks (l : Lower x b p) (s : Quiet x b t) (a : Lower (run x t) b (q+k))
    (w : Has (run x t) (b+1) m v) (e : k≤t) : allow q k m v=true := by
  have h := phaseUnique (wall l s) a
  obtain ⟨d,rfl⟩ : ∃ d,t=d+k := ⟨t-k,by omega⟩
  have u : Quiet x b d := fun j i => s j (by omega)
  have c := (wall l u).phase (u:=q) (by omega)
  rw [run_add] at w
  apply necessary c _ w
  intro i hi
  rw [←run_add]
  exact s _ (by omega)

theorem coupler (l : Lower x b p) (s : Quiet x b t) (a : Coupler.Panel (run x t) b) :
    t≤2 := by
  apply Classical.byContradiction
  intro h
  have m : Has (run x t) (b+1) 17 0xd0c7 := a.2.replace (by decide) (by decide +kernel)
  have f := lastTicks (q:=1) (k:=3) l s a.1 m (by omega)
  exact Bool.false_ne_true ((show allow 1 3 17 0xd0c7=false by decide +kernel).symm.trans f)

theorem funnel (l : Lower x b p) (s : Quiet x b t)
    (a : ForwardLoom.Funnel.Gate (run x t) b) : t=0 := by
  apply Classical.byContradiction
  intro h
  have m : Has (run x t) (b+1) 7 0x3c := a.2.replace (by decide) (by decide +kernel)
  have f := lastTicks (q:=5) (k:=1) l s a.1 m (by omega)
  exact Bool.false_ne_true ((show allow 5 1 7 0x3c=false by decide +kernel).symm.trans f)

theorem shield (l : Lower x 0 p) (s : Quiet x 0 t) (a : Meter.Shield (run x t)) :
    t=0 := by
  apply Classical.byContradiction
  intro h
  have m : Has (run x t) (0+1) 10 0x133 := a.2.replace (by decide) (by decide +kernel)
  have f := lastTicks (q:=11) (k:=1) l s a.1 m (by omega)
  exact Bool.false_ne_true ((show allow 11 1 10 0x133=false by decide +kernel).symm.trans f)

def seed (v : Bool) : Nat := if v then 0x137f904be else 0x117f904be

/-- The two-tick bound is attained for either contact value. The two
preparations differ only at b+30. Every site east of b+33 is free. -/
theorem primed (l : Lower x b 2) (d : Bool) (w : Has x (b+1) 33 (seed d)) :
    Quiet x b 2 ∧ Coupler.Panel (run x 2) b ∧ run x 2 (b+31)=d := by
  have u : Has x (b-1) 2 3 := by
    intro i hi
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · rw [Int.natCast_zero,Int.add_zero,show b-1=b-↑(1:Nat) by omega,l]
      decide
    rw [show b-1+↑(1:Nat)=b by omega,l.current]
    decide
  have f : Has (run x 2) (b+1) 31 (Coupler.key d) := by
    have h : Has x (b-1+↑(2:Nat)) 33 (seed d) := by
      rwa [show b-1+↑(2:Nat)=b+1 by omega]
    have k := (u.append h).after (m:=31) 2 (by omega)
    rw [show b-1+↑(2:Nat)=b+1 by omega] at k
    exact k.replace (by decide) (by cases d <;> decide +kernel)
  have s : Quiet x b 2 := by
    intro j hj r
    rcases show j=0 ∨ j=1 by omega with rfl|rfl
    · exact Bool.false_ne_true (r.1.symm.trans (l.current.trans (by decide)))
    have a := r.2
    change Rule30.step x (b+1)=true at a
    have g := w 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero] at g
    rw [Rule30.step,show b+1-1=b by omega,l.current,←g,
      show b+1+1=b+1+↑(1:Nat) by omega,←w _ (by decide)] at a
    cases d <;> contradiction
  refine ⟨s,⟨wall l s,f.replace (by decide) (by cases d <;> decide +kernel)⟩,?_⟩
  rw [show b+31=b+1+↑(30:Nat) by omega,←f _ (by decide)]
  cases d <;> decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry
