import Rule30.ForwardLoomRelayProbePair

/-! The physical input is necessary on every indefinitely unmarked
tape which generates a nonempty batch. Conversely, arbitrarily many
writes can precede an alarm which the edit suppresses forever. -/
namespace Rule30.ForwardLoom.RelayAll.Probe
open Rotor.Front.Pair.Compass.Queue.Flare
open Relay (program)

theorem exclusive (q : Phase) (b : Bool) (v : Word) :
    hazard (start q b) v ∨ hazard (start q (!b)) v := by
  rcases phases q with rfl|rfl|rfl
  · cases b
    · exact .inl trivial
    exact .inr trivial
  · cases b
    · exact .inr trivial
    exact .inl trivial
  have f : hazard .second v ∨ hazard .third v := by
    cases v with
    | nil => exact .inl (by change value false []≠tag true;decide)
    | cons u v =>
      cases u
      · right
        change value true (false::v)≠tag false
        rw [show value true (false::v)=.first from wrong true v];decide
      left
      change value false (true::v)≠tag true
      rw [show value false (true::v)=.first from wrong false v];decide
  cases b
  · exact f.symm
  exact f

theorem necessary (w : Word) (g : ¬marked w) (h : writes 0 w≠[]) :
    ¬rings (code.row w) ∧
    Rotor.Front.Pair.Compass.Queue.Flare.first (changed w) ((pick w).signal-(pick w).ticks) := by
  refine ⟨(result w).2 g,(trial w).1 ?_⟩
  have a := mt (verdict w).mp g
  change ¬runTest (commands 0 w) (start (RelayAll.phase 0 w) (received w)) at a
  change runTest (commands 0 w) (start (RelayAll.phase 0 w) (!received w))
  rw [script] at a ⊢
  cases e : writes 0 w with
  | nil => contradiction
  | cons b v =>
    rw [e] at a
    exact .inr ((exclusive (RelayAll.phase 0 w) (received w) v).resolve_left
      fun x => a (.inr x))

def suffix (m : Nat) := Relay.copies m ++ [true]

theorem family (m : Nat) :
    let u := twin true (suffix m)
    let v := twin false (suffix m)
    v=Relay.tape m false ∧
    (∀ j≤m,Relay.WritesPair (Relay.atStep v (3*j+2))) ∧
    (pick u).ops=(pick v).ops ∧ changed u=opening v ∧
    Rotor.Front.Pair.Compass.Queue.Flare.first (code.row u) (pick u).signal ∧
    ¬rings (changed u) ∧ ¬rings (code.row v) := by
  let u := twin true (suffix m)
  let v := twin false (suffix m)
  have h : v=Relay.tape m false := by simp [v,twin,suffix,Relay.tape,Relay.block]
  have n : ¬marked v := by
    rw [h]
    exact fun e => (by decide : false≠true) ((Feed.sourceBit m false).mp e)
  have j : writes 0 v≠[] := by intro e;cases e
  obtain ⟨silent,heard⟩ := necessary v n j
  have g := paired (suffix m)
  have d : changed u=opening v := g.2.2.2
  have e : changed v=opening u := exchange _ _ rfl (common (suffix m)).symm
    (by rw [g.2.1,g.2.2.1];decide)
  have yes : rings (code.row u) := by
    rw [e] at heard
    obtain ⟨k,a⟩ := heard.rings
    exact ⟨(pick u).ticks+k,by rw [run_add];exact a⟩
  have writes : ∀ j≤m,Relay.WritesPair (Relay.atStep v (3*j+2)) := by
    rw [h];exact Relay.writes m false
  refine ⟨h,writes,g.1,d,
    (result u).1 (Classical.byContradiction fun z => (result u).2 z yes),?_,silent⟩
  change ¬rings (changed u)
  rw [d]
  rintro ⟨k,a⟩
  exact silent ⟨(pick v).ticks+k,by rw [run_add];exact a⟩

end Rule30.ForwardLoom.RelayAll.Probe
