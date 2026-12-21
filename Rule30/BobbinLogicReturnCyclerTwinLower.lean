import Rule30.BobbinLogicReturnCyclerTwinFrame

/-! A take promotes every extra zero at either cut to an aligned
active cell. A push turns each full group of 25 aligned cells at
either cut into 625 zeros. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
open Action (act below rep)
open Drift (Sends)
open Reel (ticks)
set_option Elab.async false
set_option maxRecDepth 25000

variable {s t a b f w : Tape} {p q : Digit} {active : Bool} {c v : Control}

theorem forceTail {i : Tape} (h : act f s=t) (e : f=w++a)
    (g : Sends i a t b) (z : Gap active p b q) :
    b.length ≤ trail active q (below f s) := by
  rw [e,Action.append] at h
  have l := Stack.Countdown.cancel (h.trans g.1.symm)
  rw [e,Action.below.product,l,g.2,z.left]
  omega

theorem forceFront (e : f=w++a) (g : Sends s w t b)
    (z : Gap active p b q) :
    b.length ≤ lead active p (below f s) := by
  rw [e,Action.below.product,g.2,z.right]
  omega

theorem transfer {s t w : Tape} (g : Sends t [0] t Five.unit) (z : act w s=t) :
    trail false 4 w ≤ trail true (send 4 (below w s)).write
      (below w (s++[4])) := by
  let k := trail false 4 w
  obtain ⟨v,e⟩ := zeroEnd w
  have a : act v s=t := by
    rw [e,Action.append] at z
    exact Stack.Countdown.cancel (z.trans (Scale.copies g k).1.symm)
  have j : below w s=below v s++Five.store k := by
    conv => lhs;rw [e,Action.below.product,a]
    exact congrArg (List.append _) (Scale.copies g k).2
  rw [Action.below.append,j]
  let p := (send 4 (below v s)).write
  have h := unitFlow p k
  rw [show ∀a : Tape, below a [4]=(send 4 a).ones from fun _ => rfl,send.append]
  simp only [pre]
  have l := h.1.left (send 4 (below v s)).ones
  rw [h.2] at l
  change k≤trail true (send p (Five.store k)).write
    ((send 4 (below v s)).ones++(send p (Five.store k)).ones)
  rw [l]
  exact Nat.le_add_left _ _

theorem shiftRight (w : Tape) (p : Digit) :
    lead false 4 w≤lead true p (below w (required false 0++[p])) := by
  let k := lead false 4 w
  obtain ⟨v,e⟩ := zeroStart w
  have g : Sends (required false 0) [0] (required false 0) Five.unit :=
    promoteZero (by decide)
  have h : Sends [p] (Five.store k) [(send p (Five.store k)).write]
      (send p (Five.store k)).ones := ⟨rfl,rfl⟩
  have l := forceFront e (Sends.thenRun (Scale.copies g k) h) (unitFlow p k).1
  rw [(unitFlow p k).2] at l
  exact l

theorem endStep {o : Op} {r : Digit} (v : Control) (b : Tape)
    (e : marker r o=4::b) :
    endpoint (residual false o r v)=(send 4 (below (profile v) b)).write := by
  unfold endpoint residual
  rw [e,below]
  rfl

theorem takeLower (h : Check false (Turing.pop false) 0 v c) (g : endpoint c=4) :
    measure false v≤measure true c := by
  have x := rangePop h g
  dsimp only at x
  rw [←x,span]
  apply Nat.add_le_add _ (shiftRight (back v) _)
  have a := transfer (promoteZero (by decide : Legal 0)) (see h).1
  have e : marker 0 (Turing.pop false)=4::path false 0 := rfl
  have j := endStep v _ e
  rw [j]
  exact a

theorem pushLower {signal : Bool}
    (h : Check true (first signal 0) 0 c v) (g : endpoint v=4) :
    625*(trail true 4 (profile c)/25)+625*(lead true 4 (back c)/25) ≤ measure false v+1 := by
  have x := rangePush h (by decide) (show 0<625 by decide) g
  have z := (pushCut h (show 0<625 by decide) g).1
  dsimp only at x
  change span false 4 (below (profile c) (beginAt signal 0))
    (below (back c) (endAt signal 0))=measure false v+1 at x
  rw [←x,span]
  have b (k : Nat) : Sends (endAt signal 0) (rep stair k) (endAt signal 0)
      (ticks 0 (625*k)) := by
    rw [ticks,rep.mul]
    exact Scale.copies (afterStair signal 0) _
  obtain ⟨a,j⟩ := lastBlocks (profile c)
  obtain ⟨d,l⟩ := firstBlocks (back c)
  have e := forceTail z j (b _) (zeroGap _)
  have t := forceFront l (b _) (zeroGap _)
  rw [tickLength] at e t
  exact Nat.add_le_add e t

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
