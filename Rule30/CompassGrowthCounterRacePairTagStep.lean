import Rule30.CompassGrowthCounterRacePairTagMachine

/-!
Each command has its prescribed duration and reads a literal
head or its complement from a fixed aperture. The source transition
is the ordinary CTS rule, with no queue supplied to the observer.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
open Stop (detector)

variable {z : Row} {c : State} {n t r : Nat}

theorem At.head (a : At c z) (h : ¬CTS.halted c) : c.tape.head?=some (read c z) := by
  cases a with
  | pre0 n k i u => exact congrArg some (reads k u).1.symm
  | pre1 n k i u => exact congrArg some (reads k u).2.1.symm
  | pre2 n k i u => exact congrArg some (reads k u).2.2.symm
  | stop0 n => exact congrArg some (zero n).symm
  | send n b j u =>
    have g := (queue n j u).head.symm
    cases b <;> exact congrArg some g
  | wait n b j u =>
    have g := (waiting n j u).at_head.1.symm
    cases b <;> exact congrArg some g
  | live n j =>
    rw [run]
    exact congrArg some ((waiting n j (b:=true) (by simp)).at_head.2.2.1.symm)
  | erase e _ _ => exact congrArg some e.symm
  | stop2 e _ => exact congrArg some e.symm
  | empty _ => exact False.elim (h rfl)

theorem At.finish (a : At c z) (h : CTS.halted c) : detector.eventually z := by
  cases a with
  | empty e => exact e
  | send _ b _ _ | wait _ b _ _ => cases b <;> contradiction
  | _ => contradiction

private theorem later (g : Queue.Flare.first z t) (e : r≤t) :
    detector.eventually (run z r) := by
  refine ⟨t-r,?_⟩
  rw [←run_add,Nat.add_sub_of_le e,Stop.fires]
  exact g.1

private theorem prior {s : Nat} (h : n<loops t) (k : Kind) (d : r+s≤11) :
    Quiet (run (seed t k) (stamp n+r)) s :=
  calm k (by unfold turn count;unfold stamp loops at *;omega)

private theorem pass (w : Tape) : CTS.next (state 1 (true::w))=state 2 w := by
  change state 2 (w++[])=state 2 w
  rw [List.append_nil]

private theorem passed (w : Tape) : CTS.next (state 2 (false::w))=state 0 w := by
  simp [CTS.next,state,program]

theorem At.advance (a : At c z) (h : ¬CTS.halted c) :
    At (CTS.next c) (run z (duration c)) ∧ Quiet z (duration c) := by
  cases a with
  | pre0 n k i u =>
    change At _ (run (run _ _) 1) ∧ Quiet _ 1
    rw [←run_add]
    exact ⟨.pre1 n k i u,prior (r:=0) u k (by decide)⟩
  | pre1 n k i u =>
    change At _ (run (run _ _) 1) ∧ Quiet _ 1
    rw [←run_add]
    rw [pass]
    exact ⟨.pre2 n k i u,prior u k (by decide)⟩
  | pre2 n k i u =>
    change At _ (run (run _ _) 9) ∧ Quiet _ 9
    rw [←run_add,show stamp i+2+9=stamp (i+1) by unfold stamp;omega]
    rw [passed]
    exact ⟨handoff u k,prior u k (by decide)⟩
  | stop0 n =>
    change At _ (run (run _ _) 1) ∧ Quiet _ 1
    rw [←run_add]
    refine ⟨.empty ?_,calm _ (by rw [turn_start];omega)⟩
    rw [seed,if_neg (by decide)]
    exact later (short_first n) (by rw [turn_start];omega)
  | send n b j u =>
    change At _ (run (run _ _) 1) ∧ Quiet _ 1
    rw [←run_add,←tap_eq]
    refine ⟨?_,silent_run n j _ b u (by omega)⟩
    cases b <;> exact .wait _ _ _ u
  | wait n b j u =>
    change At _ (run (run _ _) 1) ∧ Quiet _ 1
    rw [←run_add]
    refine ⟨?_,silent_run n j _ b u (by rw [tap_eq];omega)⟩
    cases b
    · rw [u rfl]
      apply At.empty
      rw [seed,if_neg (by decide)]
      exact later (long_first n) (by rw [turn_start,tap_eq];omega)
    exact .live n j
  | live n j =>
    change At _ (run (run _ _) 9) ∧ Quiet _ 9
    rw [←run_add,show tap n j+1+9=start n (j+1) by rw [tap_eq];unfold start stamp;omega]
    exact ⟨.send n true (j+1) (by simp),fun i _ g => no_hit n ⟨_,by rw [run_add];exact g⟩⟩
  | @erase z _ e g =>
    have d : Queue.Flare.first (step z) 15 := by
      have f := g.1
      rw [show 16=1+15 by decide,run_add] at f
      refine ⟨f,fun i u => ?_⟩
      change ¬Queue.Flare.lit (run (run z 1) i)
      rw [←run_add]
      exact g.2 _ (by omega)
    exact ⟨.stop2 e d,fun i v w => g.2 i (Nat.lt_trans v (by decide)) ((Stop.fires _).mp w)⟩
  | stop2 _ g =>
    exact ⟨.empty (later g (by decide)),fun i v w => g.2 i (Nat.lt_trans v (by decide)) ((Stop.fires _).mp w)⟩
  | empty _ => exact False.elim (h rfl)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
