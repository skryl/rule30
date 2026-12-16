import Rule30.TrackBeaconSparse
import Rule30.DoubleRelayBobbinTrackThree

/-! Three actual cells identify one of the last three singleton
configurations. All comparisons are made on one moving row. -/
namespace Rule30.TrackBeacon.Stage
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (phase config)
set_option Elab.async false

variable (a : Stage) (q : Clock) {P u w : Word} {k : Nat}

theorem see (s : Spaced u) (g : (k+u.length)%4=0) (l : k%8=a.phase → 0<u.length) :
    a.fire q (q.row (age q k P u)) k=true ↔ k%8=a.phase ∧ u=a.tape := by
  simp only [fire,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨p,e⟩,d⟩,h⟩
    obtain ⟨j,r,t⟩ := a.bound p g (l p)
    rw [presence q k P u a.small.1 j,decide_eq_true_eq] at e
    rw [datum q k P u (r e)] at d
    obtain ⟨b,z,rfl⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp (l p))
    change b=true at d
    subst b
    obtain ⟨v,rfl⟩ := s.1 rfl
    have bnd : a.index≤v.length := by
      simp only [zeros,List.length_cons] at t
      omega
    rw [highTap q P v k a.small.2 bnd] at h
    have e' : ¬a.index<v.length := by
      intro e'
      rw [decide_eq_true e',Bool.xor_true] at h
      simp at h
    exact ⟨p,a.literal v s (by omega)⟩
  rintro ⟨p,rfl⟩
  have b : 5≤a.tape.length := by cases a <;> decide
  have b' := a.small
  rw [presence q k P a.tape b'.1 (by omega),decide_eq_true (by omega),datum q k P a.tape b]
  refine ⟨⟨⟨p,rfl⟩,rfl⟩,?_⟩
  rw [tape,highTap q P _ k b'.2 (by simp),List.length_replicate,
    decide_eq_false (by omega),Bool.xor_false]

def state (a : Stage) (P : Word) : CTS.Config (Shape.table P) :=
  ⟨⟨a.phase,by change a.phase<8;cases a <;> decide⟩,a.tape⟩

theorem endTime (h : Approaches P w) (b : 0<P.length) (j : Nat) :
    iterateSource CTS.next (boundary P w) j=a.state P ↔ Ends (boundary P w) (j+a.lead) := by
  cases a with
  | warning => exact h.thirty b j
  | closing => exact h.twenty b j
  | pulse => exact h.ten b j

theorem identified (p : k%8=a.phase → 0<(queue P w k).length) :
    (k%8=a.phase ∧ queue P w k=a.tape) ↔
    iterateSource CTS.next (boundary P w) k=a.state P := by
  let c := config (Shape.table P) (Weave.input w) k
  change (_ ∧ c.tape=_) ↔ c=a.state P
  have f (e : c.tape≠[]) : c.phase.val=k%8 :=
    congrArg Fin.val (HiddenTile.Ivy.Fifo.phase e)
  constructor
  · rintro ⟨d,y⟩
    have z := f (List.length_pos_iff.mp (p d))
    have u : c.phase=(a.state P).phase := Fin.ext (z.trans d)
    exact CTS.Config.mk.injEq .. |>.mpr ⟨u,y⟩
  intro h
  have e : c.tape≠[] := by rw [h];exact List.cons_ne_nil _ _
  have t := f e
  rw [h] at t ⊢
  exact ⟨t.symm,rfl⟩

end Rule30.TrackBeacon.Stage
