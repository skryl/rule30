import Rule30.CompassBellApertureSevenSoundPortClashWindow

/-! Transfer a finite prefix while the lower medium stays quiet.
The western-only contact sends after thirteen ticks. The double
contact reaches the invariant lock after two. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)
open Meet (Regular FirstLoss)

structure Cap (x : Row) (p k w : Nat) : Prop where
  low : Lower x 0 p
  high : Has x 1 k w

variable {x : Row} {m n j t p k w q d z : Nat}

theorem Cap.step (h : Cap x p k w) (l : d+q≤k)
    (g : inspect (fun _ u=>u%2^d==z) q p w=true) :
    trace x 0 p q ∧ Cap (run x q) (p+q) d z := by
  obtain ⟨r,u,a,b⟩ := inspected g 0
  have v : West (lay 0 p w) x (0+↑k) := by
    intro i hi
    by_cases e : i≤0
    · obtain ⟨s,rfl⟩ : ∃s : Nat,i=0-↑s := ⟨((0:Int)-i).toNat,by omega⟩
      rw [lower,h.low]
    obtain ⟨s,rfl⟩ : ∃s : Nat,i=0+1+↑s := ⟨(i-1).toNat,by omega⟩
    rw [upper,h.high _ (by omega),Int.zero_add]
  have tr := (v.trim (show (0:Int)+↑q≤0+↑k by omega)).trace r
  refine ⟨tr,tr.2,?_⟩
  intro i hi
  have f : u%2^d=z := beq_iff_eq.mp a
  rw [←(v.move q) _ (by omega),b,←f,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  exact (upper 0 _ _ i).symm

theorem western (l : m≤n) :
    Cap (run (row m n) (date m)) 11 24 (bits true (decide (m=n))) := by
  have e := snapshot (Nat.le_refl m) l
  rw [decide_eq_true rfl] at e
  exact ⟨(restored l).phase (by unfold date;omega),e⟩

theorem emit (l : m<n) : First (run (row m n) (date m)) 0 13 ∧
    trace (run (row m n) (date m)) 0 11 13 := by
  have a := western (Nat.le_of_lt l)
  rw [decide_eq_false (Nat.ne_of_lt l)] at a
  obtain ⟨t,f⟩ := a.step (d:=1) (q:=13) (z:=1) (by decide) (by decide +kernel)
  exact ⟨Stride.Audit.lit t f.high (by decide),t⟩

theorem close (m : Nat) : trace (run (row m m) (date m)) 0 11 2 ∧
    Locked (run (row m m) (date m+2)) 0 0 := by
  have a := western (Nat.le_refl m)
  rw [decide_eq_true rfl] at a
  obtain ⟨t,f⟩ := a.step (d:=11) (q:=2) (z:=0x43c) (by decide) (by decide +kernel)
  rw [run_add]
  exact ⟨t,f.low.phase (by decide),0x43c,by decide,f.high⟩

theorem held (l : date m+2≤t) : Locked (run (row m m) t) 0 t := by
  have a := Stride.lockMore (u:=t) (close m).2 (t-(date m+2)) (by unfold date at *;omega)
  rw [←run_add,show date m+2+(t-(date m+2))=t by omega] at a
  exact a

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
