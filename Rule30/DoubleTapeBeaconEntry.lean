import Rule30.DoubleTapeBeaconGate

/-! Mount the controller at a prescribed arrival. The old
initial row is unchanged down to 1328 cells below the selected
ray, since the first 83 digits coincide at arrival. This also
preserves a second temporal tag, which rules out early matches. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Beacon
open Ruler
open Routing.Op (LeftEq)
open Two.Feedback.Five
set_option Elab.async false

def mount (x : Row) (t : Nat) := FromRay.install x (-↑t) t material
def Incoming (x : Row) (t : Nat) (q : Bool) :=
  Launch (run x t) 0 q ∧ First x (-17) (t+7) q

variable {x : Row} {t : Nat} {q : Bool}

theorem padded {y : Row} (h : LeftEq x (Loop.pad 83 y)) (i : Int)
    (lo : -1328≤i) (hi : i<0) :
    x i=Direction.Cascade.profile 0 i := by
  have f := (Loop.load.full h).1
  have u := f (i+1328).toNat (by omega)
  rw [Loop.material,Rule30.Plan.Packed.pack_bit,decide_eq_true (by omega),Bool.true_and,
    show -↑(2*(8*83):Nat)+↑(i+1328).toNat=i by omega,
    show -16*↑(83:Nat)+↑(i+1328).toNat=i by omega] at u
  exact u

theorem Ready.profile (h : Ready x) (i : Int) (lo : -1328≤i) (hi : i<0) :
    x i=Direction.Cascade.profile 0 i :=
  padded h.input i lo hi

theorem mount.high (x : Row) (t u : Nat) (i : Int) (lo : -(t:Int)+u≤i) :
    run (mount x t) u i=run x u i := by
  apply light_cone
  intro j _ _
  exact FromRay.high _ _ _ _ _ (by omega)

theorem mount.low (x : Row) (t : Nat) : LeftEq (run (mount x t) t) material := by
  intro i hi
  rw [readFrame,mount,FromRay.low _ _ _ _ _ (by omega),show i-↑t- -↑t=i by omega]

theorem Incoming.arrive (h : Incoming x t q) :
    Ready (run (mount x t) t) ∧ run (mount x t) t 0=q := by
  refine ⟨⟨mount.low _ _,?_⟩,?_⟩
  · exact (mount.high _ _ _ _ (by omega)).trans h.1.2.2
  exact (mount.high _ _ _ _ (by omega)).trans h.1.2.1

theorem Incoming.agree {y : Row} (h : Incoming x t q)
    (high : ∀ j≥ -(t:Int), y j=x j)
    (low : ∀ j : Int, -1328≤j → j<0 → run y t j=Direction.Cascade.profile 0 j)
    (i : Int) (lo : -(t:Int)-1328≤i) : y i=x i := by
  have same (n : Nat) (le : n≤1328) : ∀ j : Int, -(t:Int)-n≤j → y j=x j := by
    induction n with
    | zero => exact fun j l => high _ (by omega)
    | succ n ih =>
      intro j l
      by_cases e : -(t:Int)-n≤j
      · exact ih (by omega) j e
      apply Pulse.finite_unique (n:=t) (fun k _ _ => ih (by omega) k (by omega))
      rw [frame,frame,low _ (by omega) (by omega),h.1.1 _ (by omega)]
  exact same 1328 (by decide) _ lo

theorem Incoming.same (h : Incoming x t q) (i : Int) (lo : -(t:Int)-1328≤i) :
    mount x t i=x i :=
  h.agree (FromRay.high _ _ _ _) h.arrive.1.profile i lo

theorem Incoming.excludes {y : Row} (h : Incoming x t q)
    (same : ∀ i : Int, -(t:Int)-1328≤i → y i=x i) {u : Nat} (lt : u<t)
    (trigger : ∀ j : Int, -33≤j → j<0 → run y u j=Direction.Cascade.profile 0 j) : False := by
  apply h.2.2.1 (u+7) (by omega)
  intro i hi
  have eq : run x (u+7+i) (-17)=run y (u+7+i) (-17) := by
    apply light_cone
    intro j _ _
    exact (same _ (by omega)).symm
  rw [eq,←h.2.1 i hi,Nat.add_assoc,Nat.add_assoc,run_add _ u,run_add _ t]
  apply light_cone
  intro j _ _
  exact (trigger j (by omega) (by omega)).trans (h.1.1 j (by omega)).symm

theorem Incoming.early (h : Incoming x t q) {u : Nat} (lt : u<t) :
    ¬alarm.fires (run (mount x t) u) := by
  intro alarmed
  apply h.excludes h.same lt
  intro j _ _
  exact (alarm.hit.mp alarmed j (by omega) (by omega)).trans
    (reference.ready.profile j (by omega) (by omega))

theorem Incoming.detect (h : Incoming x t q) (u : Nat) :
    alarm.fires (run (mount x t) u) ↔ t≤u ∧ period ∣ (u-t) ∧ q=true := by
  by_cases e : t≤u
  · have v := h.arrive.1.detect (u-t)
    rw [←run_add,Nat.add_sub_of_le e,h.arrive.2] at v
    rwa [and_iff_right e]
  exact iff_of_false (h.early (by omega)) (fun f => e f.1)

theorem Incoming.repeats (h : Incoming x t q) : Pulse.eventuallyRepeats (mount x t) := by
  have a := h.arrive.1
  have b := a.next.2.1
  rw [←run_add] at b
  apply Pulse.half_period (t+period) t period (-↑(t+period:Nat)) (by decide)
  intro j lo
  rw [frame,frame,show j+↑period+↑t=j+↑(t+period:Nat) by omega]
  exact (b.1 _ (by omega)).trans (a.1 _ (by omega)).symm

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Beacon
