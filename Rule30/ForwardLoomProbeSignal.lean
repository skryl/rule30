import Rule30.ForwardLoomProbeCross

/-! For either possible choice, the first adjacent zeros at the
origin discriminate the two eastern words. No early marker is
possible, even without a clock phase or a depth supplied at read time. -/
namespace Rule30.ForwardLoom.Probe
open Seam (doubleLow firstGap gapAt)

theorem intact (r x : Nat) (b : Bool) :
    let X := board (route r b x) x settle
    ¬doubleLow X ∧ ∀t,stop r b<t → run X t 0=true := by
  have t (s : Nat) (e : stop r b<s) : run (board (route r b x) x settle) s 0=true :=
    always _ _ _ (by rw [route_length];omega)
  refine ⟨?_,t⟩
  rintro ⟨j,f⟩
  by_cases a : j<stop r b
  · exact (skip _ _ _ _).1 _ a f
  exact Bool.false_ne_true (f.2.symm.trans (t _ (by omega)))

variable {x y r : Nat} (h : Split x y r)
include h

theorem Split.minimum (p : Watched.Control.Rail) (t : Nat) (e : t≤stop r (extra x y r)) :
    run (Watched.Control.build p x) t 0=run (Watched.Control.build p y) t 0 := by
  by_cases g : t≤r
  · exact h.common _ t g _ (by omega)
  let u := start r (extra x y r)
  have i : u≤t := by
    unfold u start
    cases extra x y r <;> simp <;> omega
  have v : stop r (extra x y r)=u+r := by unfold stop u start;omega
  rw [show t=u+(t-u) by omega,run_add,run_add _ u]
  exact (h.fork _).1.propagate (t-u) 0 (by omega)

theorem Split.signal :
    let t := stop r (extra x y r)
    let X := source x y r
    let Y := second x y r
    ¬doubleLow X ∧ firstGap Y t ∧ (∀s≤t,run X s 0=run Y s 0) ∧
      ∀s,t<s → run X s 0=true := by
  let t := stop r (extra x y r)
  let a := source x y r
  let b := second x y r
  have z : ¬doubleLow a ∧ ∀s,t<s → run a s 0=true := intact _ _ _
  obtain ⟨p,q,j⟩ := h.at_stop
  have low : run b t 0=false := (p _ (by decide)).symm.trans j
  have n : run a (t+1) 0≠run b (t+1) 0 := transfer p q j
  have k : run b (t+1) 0=false :=
    Bool.eq_false_iff.mpr fun e => n ((z.2 _ (by omega)).trans e.symm)
  refine ⟨z.1,⟨⟨low,k⟩,?_⟩,h.minimum (west x y r),z.2⟩
  intro u l g
  exact z.1 ⟨u,(h.minimum (west x y r) _ (by omega)).trans g.1,(h.minimum (west x y r) _ (by omega)).trans g.2⟩

end Rule30.ForwardLoom.Probe
