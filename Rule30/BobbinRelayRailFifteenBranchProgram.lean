import Rule30.BobbinRelayRailFifteenBranchReturn
import Rule30.BobbinRelayRailRecountCode

/-!
The generated zero flag starts an arbitrary five-state program.
One fixed OR stage then folds its final label into a period-15
count. Every program has the same footprint for both zero outcomes.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Dispatch
open RingScan Carry Shadow.Control Counter.Dispatch.Recount
set_option Elab.async false
set_option maxHeartbeats 3000000

def landing : Pipe := .head receiver.testBit 102 (.delay lead .endP)
def tailCode : Pipe := .head turn.testBit 60 landing
def roll (w : Rail.Word) : Pipe := w.foldr (fun b a =>
    .head (mask b) 36 (.delay (trits boundary) a))
  (.head Contact.plate 36 (.delay (trits boundary) tailCode))
def program (w : Rail.Word) : Pipe := .head plate 16 (.delay (trits terminal) (roll w))
def result (w : Rail.Word) (z : Bool) := active (Rail.eval w (label z))

theorem cost (w : Rail.Word) :
    (program w).width=214+36*w.length ∧ (program w).depth=10+3*w.length := by
  have h : (roll w).width=198+36*w.length ∧ (roll w).depth=7+3*w.length := by
    induction w with
    | nil => exact ⟨rfl,rfl⟩
    | cons b w ih =>
      change 36+(roll w).width=198+36*(w.length+1) ∧
        3+(roll w).depth=7+3*(w.length+1)
      omega
  change 16+(roll w).width=_ ∧ 3+(roll w).depth=_
  omega

variable {x s : Tape} {n i : Nat} {a : State} {w : Rail.Word}

theorem finishWord (h : Contact.Ready x n a ((roll w).encode s)) :
    Loaded (passes x (7+3*w.length)) (n+(198+36*w.length)) (active (Rail.eval w a)).toNat s := by
  induction w generalizing x n a with
  | nil => exact send h
  | cons b w ih =>
    rw [List.length_cons,show 7+3*(w.length+1)=3+(7+3*w.length) by omega,passes_add,
      show n+(198+36*(w.length+1))=n+36+(198+36*w.length) by omega]
    exact ih (step (b:=b) h)

theorem runWord (h : Loaded x n i ((program w).encode s)) :
    Loaded (passes x (program w).depth) (n+(program w).width) (result w (i == 0)).toNat s := by
  rw [(cost w).1,(cost w).2,show 10+3*w.length=3+(7+3*w.length) by omega,passes_add,
    show n+(214+36*w.length)=n+16+(198+36*w.length) by omega]
  exact finishWord (w:=w) (ordinary h)

theorem forceWord (h : Loaded x n i ((program w).encode s)) (v : Bool) :
    Loaded (passes (replace (passes x 3) (n+13) v) (7+3*w.length))
      (n+(program w).width) (result w v).toNat s := by
  rw [(cost w).1,show n+(214+36*w.length)=n+16+(198+36*w.length) by omega]
  exact finishWord (w:=w) (forced h v)

theorem applyPermutation (f : State → State) (e : OneToOne f)
    (h : Loaded x n i ((program (Rail.compile f)).encode s)) :
    Loaded (passes x (program (Rail.compile f)).depth)
      (n+(program (Rail.compile f)).width) (active (f (label (i == 0)))).toNat s := by
  rw [←(Rail.full f e).2]
  exact runWord h

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Dispatch
