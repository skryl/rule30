import Rule30.CanalBallotJunctionRoute

/-! The first regenerated slots carry the actual logical word. A
single canonical pulse supplies all later readings on its own. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction
open Meter.Thirteen.Cycle (solo pair)
set_option Elab.async false
set_option maxRecDepth 3200

variable {x : Row} {b s : Int} {p q e u v : Bool} {i k t z w n : Nat}

theorem Eight.edit (h : Eight x s p) (e : Bool) :
    Eight (Gate.switch x (s+34) e) s (p ^^ e) := by
  have g := Repair.setBit h e 33
  rw [show s+1+↑(33:Nat)=s+34 by omega] at g
  cases p <;> cases e <;> exact g

theorem Seed.eight (h : Seed x b p q) (e : Bool) :
    Eight (branch x (b-41) e) (b-41) (more p q ^^ e) := by
  have r : Eight (run x 14) (b-41) (more p q) :=
    low h.one.2 (by decide) (stageOne p q).2
  exact r.edit e

theorem Seed.nine (h : Seed x b p q) (e : Bool) :
    Nine (prior x (b-41) e) (b-41) (more p q ^^ e) :=
  low (h.two e).2 (by decide) (stageTwo p q e).2

theorem Seed.controls (h : Seed x b p q) (e u v : Bool) :
    let y := path x (b-41) e u v
    y 14 (b-7)=(!(more p q ^^ e)) ∧
    y 33 (b-15)=(!((more p q ^^ e) ^^ u)) ∧
    y 53 (b-22)=result p q e u v := by
  dsimp only
  rw [show b-7=b-41+34 by omega,show b-15=b-41+26 by omega,show b-22=b-41+19 by omega]
  exact ⟨(h.eight e).read.1,((h.nine e).edit u).read.1,((h.nine e).drive u v).read⟩

theorem occupied (h : Pulse x s) : Repair.two x s=solo := by
  have a : x (s+2)=true := by
    rw [show s+2=s+1+↑(1:Nat) by omega]
    exact (h.2 1 (by decide)).symm
  rw [Repair.two,h.now.2,a]
  rfl

theorem Seed.front (h : Seed x b p q) (a : allowed e u v=true) :
    let y := path x (b-41) e u v
    Junction.eight (y 14) (b-41)=(if more p q ^^ e then solo else pair) ∧
    Repair.zero (y 33) (b-41)=(if (more p q ^^ e) ^^ u then pair else solo) ∧
    Repair.one (y 53) (b-41)=[result p q e u v] ∧
    Repair.two (y 129) (b-41)=(if result p q e u v then solo else []) := by
  refine ⟨(h.eight e).read.2,((h.nine e).edit u).read.2,
    congrArg List.singleton ((h.nine e).drive u v).read,?_⟩
  cases r : result p q e u v with
  | true =>
    have g := (h.deliver a r 0).2
    rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero,Nat.mul_zero,Nat.add_zero] at g
    exact occupied g
  | false =>
    have g := (h.lock a r).1.1 76 (by decide)
    have z : run (remaining x (b-41) e u v) 76 (b-41+1)=false :=
      Bool.eq_false_iff.mpr (fun j => g.2 ⟨g.1.current,j⟩)
    rw [show 129=53+76 by decide,after53,Repair.two,z]
    rfl

theorem pulseRead (h : Pulse x b) : Repair.Show (run x) (b-41) 33 false false := by
  have a : Sense x b true (x (b+2)) (x (b+3)) := ⟨h.1,h.now.2,rfl,rfl⟩
  have r : Nine (run x 33) (b-41) true :=
    (a.logic (y:=run x) (t:=0) (Screen.ordinary _ _ _ _)).2
  have z := Nine.copy (y:=run x) (t:=33) r (Screen.ordinary _ _ _ _)
  exact ⟨r.read.2,congrArg List.singleton z.read,occupied h.transfer.2⟩

theorem Seed.later (h : Seed x b p q) (a : allowed e u v=true)
    (r : result p q e u v=true) (n : Nat) :
    Repair.Show (path x (b-41) e u v) (b-41-82*↑(n+1:Nat)) (33+258*(n+1)) false false := by
  have z := pulseRead (h.deliver a r (2*n+1)).2
  let t := 129+129*(2*n+1)
  have g (i : Nat) := Junction.later x (b-41) e u v (t:=t) (by unfold t;omega) i
  unfold Repair.Show
  rw [show 33+258*(n+1)=t+33 by unfold t;omega,Nat.add_assoc t 33 20,Nat.add_assoc t 33 96,
    g,g,g,show b-41-82*↑(n+1:Nat)=b-41-41*↑(2*n+1:Nat)-41 by omega]
  exact z

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction
