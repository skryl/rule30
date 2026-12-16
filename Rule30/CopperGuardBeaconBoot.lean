import Rule30.CopperGuardBeaconGuard

/-!
Both batches of the loader finish without any phase-six high.
From then on phase six is exactly the guarded source boundary.
No input-dependent arming threshold is needed.
-/
namespace Rule30.Copper.GuardBeacon
open Rotor.Front.Pair.Compass
open CTS (Program Config)
open Pulse (Word)
open Queue.Flare.Focus.Path (state)
open GuardSentinel (program key input socket)
open Siren (after)

theorem oldest {p : Program} (s : Config p) (i : Nat) (h : i<s.tape.length) :
    (after s i).tape.headD true=(s.tape[i]?).getD true := by
  induction i generalizing s with
  | zero =>
    cases s with
    | mk a v => cases v <;> rfl
  | succ i ih =>
    cases s with
    | mk a v =>
      cases v with
      | nil => contradiction
      | cons b v =>
        change i+1<(b::v).length at h
        rw [List.length_cons] at h
        change (after (CTS.next (p:=p) ⟨a,b::v⟩) i).tape.headD true=_
        rw [ih _ (by cases b <;> simp [CTS.next] <;> omega)]
        cases b <;> simp [CTS.next,List.getElem?_append_left (by omega : i<v.length)]

theorem safeHead {p : Program} (s : Config p) (k i : Nat) (a : Safe k s.tape)
    (h : i<s.tape.length) (f : (k+i)%24=6) :
    (after s i).tape.headD true=false := by
  rw [oldest _ _ h,List.getElem?_eq_getElem h]
  have z := a i f
  rw [List.getElem?_eq_getElem h] at z
  exact Bool.eq_false_iff.mpr (fun e => z (congrArg some e))

theorem boot (p : Program) (v : Word) (k : Nat) (a : k<GuardFork.enter (program p) v)
    (f : k%24=6) : (GuardFork.current (program p) v true k).tape.headD true=false := by
  by_cases g : k<GuardFork.index (program p) v
  · exact safeHead (GuardFork.start (program p) v true) 0 k (firstBatch p v)
      (by change k<(GuardFork.input (program p) v true).length;rw [(GuardFork.length ..).2];exact g)
      (by omega)
  have l : k<GuardFork.send (program p) v := by
    rw [GuardFork.enter] at a
    have h : GuardFork.send (program p) v%24=5 := by
      rw [GuardFork.send,GuardFork.index,GuardFork.early,GuardFork.cycle,cost24]
      omega
    omega
  let j := GuardFork.index (program p) v
  rw [show k=j+(k-j) by unfold j;omega,GuardFork.transition,GuardFork.generated]
  exact safeHead (GuardFork.cfg (program p) 3 (GuardFork.output (program p) v true)) j (k-j)
    (secondBatch p v) (by
      change k-j<(GuardFork.output (program p) v true).length
      rw [GuardFork.lengthOutput]
      rw [GuardFork.send] at l
      unfold j
      omega) (by unfold j;omega)

theorem keyLaw (p : Program) (w : Word) (i : Nat) :
    key p w i=key p w 0+24*i ∧ key p w i%24=6 := by
  unfold key GuardFork.inner GuardFork.enter GuardFork.send GuardFork.index
    GuardFork.early GuardFork.cycle
  rw [cost24]
  omega

theorem locate (p : Program) (w : Word) (k : Nat) (f : k%24=6)
    (h : (state (socket p w).prog (input p w) k).tape.headD true=true) :
    ∃ i, k=key p w i := by
  by_cases a : k<key p w 0
  · have e : k<GuardFork.enter (program p) (GuardSentinel.guard w) := by
      unfold key GuardFork.inner at a
      omega
    have g := boot p _ _ e f
    exact False.elim (Bool.noConfusion (g.symm.trans h))
  have b := (keyLaw p w 0).2
  refine ⟨(k-key p w 0)/24,?_⟩
  rw [(keyLaw p w _).1]
  omega

end Rule30.Copper.GuardBeacon
