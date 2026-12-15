import Rule30.CompassBellApertureSevenSoundPortLogicPath

/-! Controls for causal interpretation. A tap edit can leave a
later tap intact despite changing the ultimate stationary report.
On a separate infinite branch one tap edit creates a report. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Logic
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry
open Tower.Sentry renaming flip → flipCell
open Watched.Control.Motion.Vault (Ray.walk)

theorem later {x : Row} {z : Nat} (h : Fast.Top x 1 z) (t i d j : Nat) :
    run (flipCell (run x t) (1+↑t+↑i)) d (1+↑t+↑j+↑d)=
      (Ray.walk (Ray.walk z t ^^^ 2^i) d).testBit j := by
  have e : Fast.Top (run x t) (1+↑t) (Ray.walk z t) := by
    intro k
    rw [show (1:Int)+↑t+↑k=1+↑k+↑t by omega]
    exact h.run t k
  exact (Canal.Fork.switch e i).run d j

theorem chain :
    let x := physical false true true
    let y := flipCell (run x 18) 56
    let z := flipCell (run x 86) 123
    let w := flipCell (run x 110) 145
    run x 86 123=false ∧ run x 110 145=true ∧ run x 126 158=false ∧
    run y 68 123=true ∧ run z 24 145=true ∧ run z 40 158=false ∧ run w 16 158=true := by
  have h := top false true true
  refine ⟨(h.run 86 36).trans ?_,(h.run 110 34).trans ?_,(h.run 126 31).trans ?_,
    (later h 18 37 68 36).trans ?_,(later h 86 36 24 34).trans ?_,
    (later h 86 36 40 31).trans ?_,(later h 110 34 16 31).trans ?_⟩
  all_goals decide +kernel

private def hits (_ w : Nat) := w.testBit 0
private def changed (t w : Nat) := Canal.inspect hits 588 t (w ^^^ 2^72)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private theorem check : Canal.inspect changed 34 0 (payload true true true)=true := by
  decide +kernel

theorem reverse :
    let c := clock true true true
    let y := flipCell (run c.x 34) 73
    Reached c 1 17 ∧ Binary.parse c 6 (c.row 17) 1 [true,true]=true ∧
    c.tap 2+34=73 ∧ run c.x 34 73=false ∧
    BinaryCut.Rejected c 6 34 1 ∧ Rings c.x ∧
    (∀u<589,face (run y u)=beat (34+u)) ∧ alarmBit.fires (run y 589) := by
  intro c y
  have h : Fast.Top c.x 1 (payload true true true) := top true true true
  have l : Live true true true 1 := fun i _=>nonempty true true true rfl i
  have v : BinaryCut.Check (payload true true true) 2 17 6 1 34 38 ⟨3,29,37,36,33⟩ :=
    by decide +kernel
  obtain ⟨o,r⟩ := BinaryCut.reject (c:=c) (k:=1) (t:=34) (m:=6) (i:=38) h _ v
  refine ⟨path true true true l,((rankAt true true true l).2.1 1 [true,true]).mpr ⟨rfl,rfl⟩,
    by rw [o];rfl,(h.run 34 38).trans (by decide +kernel),r,(ongoing true true true rfl).2.1,?_⟩
  obtain ⟨_,z,q,f⟩ := Canal.inspected check 0
  obtain ⟨g,s,u,w⟩ := Canal.inspected (ok:=hits) (k:=588) q 0
  have eq : y=Canal.lay 0 34 (z ^^^ 2^72) := by
    change flipCell (run (Canal.lay 0 0 (payload true true true)) 34) (0+1+↑(72:Nat))=_
    rw [f,Canal.complement]
  have a : Watched.alarm.fires (run (Canal.lay 0 34 (z ^^^ 2^72)) 588) := by
    rw [Canal.atZero,Canal.hit,g.2.current,w,Canal.top]
    exact ⟨rfl,u⟩
  rw [eq]
  constructor
  · intro i m
    by_cases p : i<588
    · exact normal (g.1 i p).1
    rw [show i=588 by omega]
    exact normal g.2
  exact (alarmBit_iff _).mpr (disturbed g.2 a (by decide))

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Logic
