import Rule30.DoubleTapeBeaconClock

/-! A single fixed contiguous detector. To test for a spurious
match, splice the genuine controller onto the candidate's upper
half. The finite match protects both clock columns for a whole
period, so the candidate must be a true checkpoint. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Beacon
open Routing.Op (LeftEq Pins)
open Two.Feedback.Five
set_option Elab.async false

def matcher (r : Row) (n : Nat) : Detector :=
  ⟨-↑n,List.ofFn (fun j : Fin (n+2) => r (-↑n+j.val)),by simp⟩

def reference := Guarded.constant tile true
def alarm := matcher reference 105638

variable {x y : Row} {t : Nat}

theorem matcher.hit (r : Row) (n : Nat) :
    (matcher r n).fires x ↔ ∀ i : Int, -↑n≤i → i≤1 → x i=r i := by
  constructor
  · intro f i lo hi
    have e := f ⟨(i+n).toNat,by simp [matcher];omega⟩
    simp only [matcher,List.get_eq_getElem,List.getElem_ofFn] at e
    rwa [show -↑n+↑(i+n).toNat=i by omega] at e
  intro h j
  have u := j.isLt
  simp only [matcher,List.length_ofFn] at u
  simp only [matcher,List.get_eq_getElem,List.getElem_ofFn]
  exact h _ (by omega) (by omega)

theorem alarm.hit : alarm.fires x ↔ ∀ i : Int, -105638≤i → i≤1 → x i=reference i :=
  matcher.hit _ _

theorem reference.ready : Ready reference := Guarded.start _ _

theorem reference.finite (y : Row) : Pins reference (period+period) (plan (plan y)) := by
  have a : LeftEq reference (plan material) := reference.ready.input
  have v : LeftEq material (plan material) := fun i hi =>
    (reference.ready.1 i hi).symm.trans (a i hi)
  have f : Pins material period (plan y) := by
    have e := plan.pins (x:=material) (y:=y) (k:=0) (fun _ _ _ => by omega)
    exact fun i lo hi => (v i hi).trans (e i lo hi)
  exact fun i lo hi => (a i hi).trans (plan.pins f i lo hi)

theorem alarm.command (a : alarm.fires x) : x 0=true ∧ x 1=true := by
  have f := alarm.hit.mp a
  exact ⟨f 0 (by decide) (by decide),(f 1 (by decide) (by decide)).trans reference.ready.2⟩

theorem Ready.aligned (h : Ready x) : alarm.fires x ↔ x 0=true := by
  refine ⟨fun a => (alarm.command a).1,?_⟩
  intro b
  apply alarm.hit.mpr
  intro i _ hi
  by_cases e : i<0
  · exact (h.1 i e).trans (reference.ready.1 i e).symm
  by_cases u : i=0
  · exact u.symm ▸ b
  rw [show i=1 by omega,h.2,reference.ready.2]

theorem alarm.track (a : alarm.fires y) (h : Ready x) (lt : t<period) :
    watch y t=watch x t := by
  let z : Row := fun i => if i<0 then material i else y i
  have g : Ready z := ⟨fun _ hi => if_pos hi,(if_neg (by decide : ¬(1:Int)<0)).trans
    (alarm.command a).2⟩
  have e (i : Int) (lo : -105638≤i) : y i=z i := by
    unfold z
    split
    · exact (alarm.hit.mp a i lo (by omega)).trans (reference.ready.1 i (by omega))
    rfl
  apply Eq.trans _ (g.same h t)
  unfold period at lt
  have l (i : Int) (lo : -14000≤i) : run y t i=run z t i := by
    apply light_cone
    intro j _ _
    exact e _ (by omega)
  rw [watch,watch,l (-14000) (by decide),l (-13999) (by decide)]

theorem Ready.detect (h : Ready x) (t : Nat) :
    alarm.fires (run x t) ↔ period ∣ t ∧ x 0=true := by
  have atTurn (d : period ∣ t) : alarm.fires (run x t) ↔ x 0=true := by
    obtain ⟨n,rfl⟩ := d
    rw [(h.cycle n).1.aligned,(h.cycle n).2]
  refine ⟨fun a => ?_,fun b => (atTurn b.1).mpr b.2⟩
  have e : period ∣ t := by
    apply h.phase
    intro u lt
    rw [watch.later]
    exact alarm.track a h lt
  exact ⟨e,(atTurn e).mp a⟩

theorem Ready.persistent (h : Ready x) (n t : Nat) :
    let z := cut (run x (period*n))
    alarm.fires (run z (period-1211+t)) ↔ period ∣ t ∧ x 0=false := by
  dsimp only
  obtain ⟨a,q⟩ := h.cycle n
  obtain ⟨b,r⟩ := a.switched
  rw [run_add,b.detect,r,q]
  simp

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Beacon
