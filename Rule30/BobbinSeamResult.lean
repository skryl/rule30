import Rule30.BobbinSeamNetwork
import Rule30.BobbinSeamCross

/-! Two literal highs, their clock-tap readback, and a fixed spatial 01 alarm.
The launch dates use the binary queue reader. The guard tests the two inputs independently. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seam
open Action (act below rep)
open Pops (steps)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

open HiddenTile.Ivy.Fifo (Word line)

variable {w w' : Word} {t : Nat} {x y z C : Tape} {p q : Digit} {j k m n : Nat}

open Rotor.Front.Pair.Compass

theorem machine (a b : Bool) :
    let z := (Hinge.encoding test).row [a,b]
    let s := CTS.initial source (test.input [a,b])
    Hinge.simulation.Rel s z ∧
    (Watched.alarm.eventually z ↔ Halts CTS.next CTS.halted s) ∧
    (Watched.alarm.eventually z ↔ (a ^^ b)=true) ∧
    ((a ^^ b)=true →
      ∃ i,command tick<i ∧ Hinge.seen test [a,b] i [] ∧
        (∀ j,j<i → ¬Hinge.seen test [a,b] j []) ∧
        Hinge.time test [a,b] i<Hinge.due test [a,b] ∧
        Watched.Control.First z (Hinge.due test [a,b])) ∧
    ((a ^^ b)=false →
      (∀ t,¬Watched.alarm.fires (run z t)) ∧
      ∀ T L,∃ i v,T<Hinge.time test [a,b] i ∧ L<List.length v ∧ Hinge.seen test [a,b] i v) := by
  dsimp only
  rw [Hinge.installed]
  refine ⟨Hinge.begins _ _,Hinge.sound _ _,Hinge.detector test [a,b],?_,?_⟩
  · intro h
    obtain ⟨i,l,_,d,u,c,f,g,e,j⟩ := Hinge.finalQueue test [a,b] h
    exact ⟨i,l,d,u,by omega,j⟩
  intro h
  refine ⟨Hinge.quiet test [a,b] h,?_⟩
  have q : line source (test.input [a,b]) (command tick)=
      (a ^^ b)::suffix (a.toNat+b.toNat) := issued [a,b]
  have grow := (choice _ q (by rw [command,aligned];rfl)).2.1 h
  intro T L
  obtain ⟨i,l,d⟩ := grow (T+1) L
  have f := Hinge.forever test [a,b] h i
  exact ⟨i,_,Nat.lt_of_lt_of_le l (Hinge.elapsed _ _ f),d,Hinge.read _ _ f rfl⟩

theorem causal (a b : Bool) :
    Hinge.Command test [a,b] (command 235) 0 (a || b) P ∧
    Hinge.Command test [a,b] (command 240) 0 (a && b) P ∧
    Hinge.Command test [a,b] (command tick) 3 (a ^^ b) [false] ∧
    (∀ y,line source y (command 235)=(!(a || b))::saved a b →
      ((∃ i,line source y i=[]) ↔ (a ^^ b)=false)) ∧
    (∀ y,line source y (command tick)=(!(a ^^ b))::suffix (a.toNat+b.toNat) →
      ((∃ i,line source y i=[]) ↔ (a ^^ b)=false)) := by
  obtain ⟨u,v,f⟩ := gates a b
  refine ⟨u,v,f,fun _ h => earlyFlip a b (by rw [command,aligned];rfl) h,?_⟩
  intro y e
  rw [((finalChoice a b _).2.2 y e).1]
  cases a ^^ b <;> decide

theorem both (a b c d : Bool) (e : (a || b)=true) :
    Hinge.seen test [a,b] (command 235) (pairEdit a b (a || b) (a && b)) ∧
    (∃ y,line source y (command 235)=pairEdit a b c d) ∧
    (∀ y,line source y (command 235)=pairEdit a b c d →
      ((∃ j,line source y j=[]) ↔ (c ^^ d)=true) ∧
      ((c ^^ d)=false → Pops.Growing y)) := by
  rw [(originalPair _ _).2]
  exact ⟨(alternate a b c).1,⟨_,(Spool.restart _ _ 0).1⟩,
    fun _ h => joint a b c d e (by rw [command,aligned];rfl) h⟩

theorem contact (a b : Bool) :
    let r := Hinge.rig test [a,b]
    let z := (Hinge.encoding test).row [a,b]
    let i := command (originXor a b)+1
    let j := command tick
    let K := (Copper.GuardAtlas.code test.accept [a,b]).length
    let pt := r.point r.visit r.pin
    let t := Hinge.crossing test [a,b]
    Wire test [a,b] i (j-i) (a ^^ b) ∧
    Pulse test [a,b] (command (originXor a b)) (j+1) ∧
    Hinge.view test [a,b] j r.pin=(!(a ^^ b)) ∧
    run z (Hinge.instant test [a,b] K) (Hinge.station test [a,b] 0+4)=(a ^^ b) ∧
    run z t pt=(!(a ^^ b)) ∧
    flipRaw test [a,b] i (j-i) t pt=(a ^^ b) ∧
    (∀ s,¬Watched.alarm.fires (Hinge.flip test [a,b] r.visit s)) := by
  dsimp only
  rw [Hinge.installed]
  have g := returnedXor a b
  have e := Hinge.firstContact test [a,b]
  have r := Generated.contact _ _ g
  refine ⟨g.link,?_,e.2.1,e.2.2.1,r.1,r.2,Hinge.blocked _ _⟩
  have h := g.producer.input
  cases y : line source (test.input [a,b]) (command (originXor a b)) with
  | nil => rw [y] at h;cases h
  | cons d v =>
    rw [y,List.head?_cons,Option.some.injEq] at h
    subst d
    have z := (writes _ _ y _ (List.getElem?_eq_some_iff.mp g.child).choose).mpr rfl
    rwa [g.address] at z

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
