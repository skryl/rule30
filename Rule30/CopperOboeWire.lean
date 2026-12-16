import Rule30.CopperOboeDial

/-! The later sender pin is on the same physical wire as the generated head. A diagnostic flip at the launch reverses the pin and rules out the original same-head parses. -/
namespace Rule30.Copper.Oboe
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

namespace Job
variable (z : Job) (v : Bool)

theorem liveSource : Track.Latch.Emitter Verse.P (z.word v) (z.stop v) :=
  Track.Latch.Script.correct z.built.code (z.start v)

theorem continuing (j : Nat) : live z.rig.prog (z.tape v) j :=
  fun i _ => (z.liveSource v).ongoing i

theorem physical (j : Nat) :
    let c := Chant.reader z.rig (z.tape v)
    let x := Chant.moving z.rig (z.tape v) j
    (∀i w,parse c z.rig.width x i w=true ↔ j=i ∧ w=(iterateSource CTS.next (z.root v) j).tape) ∧
      ∃t,0<t ∧ (∀w,Move c (shape Verse.machine) x w ↔ w=t) ∧
        z.rig.time (z.tape v) j+z.rig.period*t=z.rig.time (z.tape v) (j+1) :=
  Chant.simulation z.rig (z.tape v) j (z.continuing v (j+1))

theorem generated {j : Nat} (l : j≤z.chosen) :
    (iterateSource CTS.next (z.root v) j).tape.head?=some (Chant.raw z.rig (z.tape v) j) :=
  Chant.literal z.rig (z.tape v) l (z.continuing v (j+1))

theorem capacity (j : Nat) : (iterateSource CTS.next (z.root v) j).tape.length≤z.cap j := by
  have d := (Queue.Binary.reaches (c:=Chant.reader z.rig (z.tape v)) rfl (z.continuing v j)).2.2
  change _≤(z.number v).log2+j*((z.host 0).width-1) at d
  refine Nat.le_trans d (Nat.add_le_add_right ?_ _)
  cases v
  · exact Nat.le_max_left _ _
  exact Nat.le_max_right _ _

theorem before : z.rig.strobe (z.tape v) z.chosen<z.reserve := by
  have g := Verse.bound _ (z.capacity v z.chosen)
  have f := Nat.mul_lt_mul_of_pos_left g (Nat.two_pow_pos z.chosen)
  rw [←Nat.pow_add] at f
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ (z.number v)) f

theorem reads : Scale.Reads z.rig (z.tape v) v := by
  refine ⟨(z.decision v).1,(z.decision v).2,?_,z.contact v⟩
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le (z.before v) (z.setting _ v).1)
    (Unison.bright z.rig)

theorem signal : Chant.raw z.rig (z.tape v) z.chosen=v :=
  Option.some.inj ((z.generated v (Nat.le_refl _)).symm.trans (z.decision v).2)

theorem veto :
    run (Unison.changeBit z.rig (z.tape v)) (z.rig.tick-z.rig.time (z.tape v) z.chosen)
      (Chant.port z.rig)= !v :=
  (Unison.carries z.rig (z.tape v) (Nat.le_of_lt (z.reads v).earlier)).trans
    (congrArg Bool.not (z.contact v))

theorem invalid (i : Nat) (w : Word) :
    let q := z.rig
    let u := z.tape v
    let y : Row := fun j => Unison.changeBit q u (j-Chant.base q+↑(q.time u q.command))
    ¬parse (Chant.reader q u) q.width y i (v::w)=true :=
  Scale.cancel z.rig (z.tape v) v (z.reads v) (z.continuing v _) i w

theorem common (b : Bool) {t : Nat} (g : t≤z.rig.tick+1) {i : Int} (f : i≤41) :
    run (z.row v) t i=run (z.row b) t i :=
  Chant.prior z.rig (z.tape v) (z.tape b) g f

end Job

end Rule30.Copper.Oboe
