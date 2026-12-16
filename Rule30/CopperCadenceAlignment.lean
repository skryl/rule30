import Rule30.CopperCadenceSource

/-! The copy pass and both boundaries are free of false signatures. The control branch can produce a triple only in the supplied continuation. -/
namespace Rule30.Copper.Cadence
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
open Chant (K wait seedTape extra delta)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

variable (P : Word) (n : Nat) (z : Word)

theorem early (i : Nat) (h : i<K n) :
    High (start P n z false) i → i=0 ∨ i=8 := by
  intro a
  have short : i<(extra n).length := by rw [Chant.long];exact h
  have u : (start P n z false).tape=extra n++script z := rfl
  rw [High,(Track.Timing.cut _ _ (by rw [u,List.length_append];omega)).2,
    u,List.getElem?_append_left short] at a
  apply Chant.startOnly P n i h
  rw [High,(Track.Timing.cut _ _ short).2]
  exact a

theorem aligned (i : Nat) (h : (codes z)[i]?=some true) :
    i+4<(codes z).length ∧ (i%4=0 ∨ i%4=1) := by
  rw [codes,List.length_append] at *
  by_cases k : i<(Weave.input (false::z)).length
  · rw [List.getElem?_append_left k] at h
    have a := (Track.Triple.first (false::z)).2 _ h
    exact ⟨by omega,a.2⟩
  rw [List.getElem?_append_right (Nat.le_of_not_gt k)] at h
  have t : ∀j : Fin tail.length,tail[j.val]?=some true → j.val=8 ∨ j.val=20 := by decide
  have e := t ⟨_,(List.getElem?_eq_some_iff.mp h).choose⟩ h
  change i-(Weave.input (false::z)).length=8 ∨ i-(Weave.input (false::z)).length=20 at e
  rw [Weave.length] at k e ⊢
  rw [show tail.length=30 from rfl]
  omega

theorem noEarly (i : Nat) (l : i<(codes z).length) :
    ¬ Triple (staged P z) i := by
  intro g
  have a := aligned z i ((Track.Timing.cut (staged P z) i l).2.symm.trans g.1)
  have e : (codes z).length≤i+10 := by
    apply Nat.le_of_not_gt
    intro m
    have b := aligned z _ ((Track.Timing.cut (staged P z) (i+10) m).2.symm.trans g.2.1)
    omega
  let j := i+10-(codes z).length
  have t : High (Track.Latch.initial P (word z)) j := by
    have h := g.2.1
    rw [High,show i+10=(codes z).length+j by unfold j;omega,plus,transfer] at h
    exact h
  have v : High (Track.Latch.initial P (word z)) (j+10) := by
    have h := g.2.2
    rw [High,show i+20=(codes z).length+(j+10) by unfold j;omega,plus,transfer] at h
    exact h
  have y : 16≤(Track.Latch.initial P (word z)).tape.length := by
    change 16≤(Weave.input (word z)).length
    rw [Weave.length,word,List.length_append,List.length_cons,List.length_singleton]
    omega
  have r := Track.Triple.cross (Track.Triple.first (word z)) t v (by unfold j;omega)
  unfold j at r
  omega

theorem onlyAfter (i : Nat) (e : Triple (start P n z false) i) : startAt n z≤i := by
  by_cases h : i<K n
  · have a := early P n z _ h e.1
    have b := early P n z (i+10) (by unfold K wait at *;omega) e.2.1
    omega
  have p := Track.Triple.later (pass P n z) (Nat.le_of_not_gt h) e
  unfold startAt
  exact Nat.le_of_not_gt (fun v => noEarly P z _ (by omega) p)

end Rule30.Copper.Cadence
