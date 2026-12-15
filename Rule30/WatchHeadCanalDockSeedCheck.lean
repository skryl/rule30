import Rule30.WatchHeadCanalDockSeedLine

/-! Exact packed traces for the ordinary orbit and two separate
single-cell interventions. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed
open Fast (Top)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

variable {x : Row} {z k t : Nat}

theorem finish (a : Top x (-↑k) z) : Top (run x k) 0 (Ray.walk z k) := by
  intro i
  have p := a.run k i
  rw [frame,show -↑k+↑i+↑k=(0:Int)+↑i by omega] at p
  exact p

theorem bit (a : Top x (-↑k) z) {i : Int} {j : Nat} (p : -↑k+↑j+↑t=i) :
    run x t i=(Ray.walk z t).testBit j := by
  have e := a.run t j
  rw [frame,p] at e
  exact e

theorem edit (a : Top x (-↑k) z) {i : Int} {j d : Nat} (h : t+d=k)
    (p : -↑k+↑j+↑t=i) :
    Top (flip (run x t) i) (-↑d) (Ray.walk z t ^^^ 2^j) := by
  intro u
  rw [flip,trial,Nat.testBit_xor,Nat.testBit_two_pow,
    bit (t:=t) a (j:=u) (i:= -↑d+↑u) (by omega),
    bit (t:=t) a (j:=j) (i:=i) p]
  by_cases e : j=u
  · rw [if_pos (by omega),decide_eq_true e,Bool.xor_true,e]
  rw [if_neg (by omega),decide_eq_false e,Bool.xor_false]

def suppressed (x : Row) (d : Nat) :=
  (∀ i≤d, ¬detector.fires (run x i)) ∧ run x d 0=true

theorem darkened (a : Top x (-↑k) z) (g : scan k z=true)
    (q : (Ray.walk z k).testBit 0=true) : suppressed x k := by
  have h : run x k 0=true := ((finish a) 0).trans q
  refine ⟨?_,h⟩
  intro i l
  by_cases r : i=k
  · subst i
    exact fun p => Bool.false_ne_true ((necessary p).1.1.symm.trans h)
  exact prior a g i (by omega)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option exponentiation.threshold 30000

private theorem normal : scan 7090 z10=true := by decide +kernel
private theorem hit : Ray.walk z10 7090%2^15=1494 := by decide +kernel
private theorem bit0 : (Ray.walk z10 7090).testBit 0=false := by decide +kernel

theorem top10 : Top live.x (-↑(7090:Nat)) z10 := by rw [row];exact full

theorem arrival10 :
    (∀ i<7090, ¬detector.fires (run live.x i)) ∧
    detector.fires (run live.x 7090) ∧ run live.x 7090 0=false :=
  ⟨prior top10 normal,heard (finish top10) hit,((finish top10) 0).trans bit0⟩

theorem levels : run live.x 0 (-765)=false ∧ run live.x 770 0=true ∧
    run live.x 818 32=false ∧ run live.x 7090 0=false := by
  rw [bit top10 (j:=6325) (t:=0) (i:= -765) (by decide),
    bit top10 (j:=6320) (t:=770) (i:=0) (by decide),
    bit top10 (j:=6304) (t:=818) (i:=32) (by decide),arrival10.2.2]
  decide +kernel

private theorem firstEdit : scan 7090 (Ray.walk z10 0 ^^^ 2^6325)=true := by decide +kernel
private theorem nextEdit : scan 6272 (Ray.walk z10 818 ^^^ 2^6304)=true := by decide +kernel

theorem removeOrigin :
    suppressed (flip (run live.x 0) (-765)) 7090 :=
  darkened (edit top10 (t:=0) (j:=6325) (d:=7090) (by decide) (by decide))
    firstEdit (by decide +kernel)

theorem removeParent :
    suppressed (flip (run live.x 818) 32) 6272 :=
  darkened (edit top10 (t:=818) (j:=6304) (d:=6272) (by decide) (by decide))
    nextEdit (by decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed
