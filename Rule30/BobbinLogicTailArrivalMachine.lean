import Rule30.BobbinLogicTailArrivalRoute
import Rule30.BobbinLogicReturnSampleResult

/-! A finite audit for an unbounded two-counter implementation.
Its witness is a table of initial registers and ordinary source path
certificates, one per instruction branch. No fuel occurs in its input. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Arrival
open Sample (Frame)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

variable {Q : Type}

structure Book (Q : Type) where
  frame : Q → Frame
  path : Q → Bool → List Move
  finish : Q → Nat
  endCursor : Q → Digit

def terminal (p : Digit) : Frame := ⟨p,[],[],[],[],[]⟩

theorem ended (p : Digit) (x y : Nat) : ((terminal p).load x y).ones=[] := by
  simp [terminal,Frame.load,Sample.noUnit]

def Book.state (f : Book Q) (s : Two.Config Q) := (f.frame s.pc).load s.x s.y

def valid (f : Book Q) (q : Q) : Two.Instr Q → Bool
  | .halt => Sample.quick (f.frame q) (terminal (f.endCursor q)) (f.finish q)
  | .incX r => ok (f.frame q) (f.frame r).moreX (f.path q false)
  | .incY r => ok (f.frame q) (f.frame r).moreY (f.path q false)
  | .decX n z =>
    ok (f.frame q).zeroX (f.frame z).zeroX (f.path q false) &&
    ok (f.frame q).moreX (f.frame n) (f.path q true)
  | .decY n z =>
    ok (f.frame q).zeroY (f.frame z).zeroY (f.path q false) &&
    ok (f.frame q).moreY (f.frame n) (f.path q true)

def Valid (f : Book Q) (p : Q → Two.Instr Q) := ∀q,valid f q (p q)=true

variable {f : Book Q} {p : Q → Two.Instr Q}

theorem halting (h : Valid f p) (s : Two.Config Q) (g : Two.stopped p s) :
    drains (f.state s) := by
  have a := h s.pc
  unfold Two.stopped at g
  rw [g,valid,Sample.fast] at a
  exact ⟨f.finish s.pc,by rw [Book.state,a,ended]⟩

theorem advance (h : Valid f p) (s : Two.Config Q) (g : ¬Two.stopped p s) :
    Ahead (f.state s) (f.state (Two.step p s)) 1 := by
  rcases s with ⟨q,x,y⟩
  have a := h q
  unfold Two.stopped at g
  unfold Book.state Two.step
  dsimp only at *
  cases z : p q with
  | halt => exact False.elim (g z)
  | incX r =>
    rw [z,valid] at a
    simpa only [Frame.moreX_eq] using certifies a x y
  | incY r =>
    rw [z,valid] at a
    simpa only [Frame.moreY_eq] using certifies a x y
  | decX n r =>
    rw [z,valid,Bool.and_eq_true] at a
    cases x with
    | zero => simpa only [Frame.zeroX_eq] using certifies a.1 0 y
    | succ x => simpa only [Frame.moreX_eq] using certifies a.2 x y
  | decY n r =>
    rw [z,valid,Bool.and_eq_true] at a
    cases y with
    | zero => simpa only [Frame.zeroY_eq] using certifies a.1 x 0
    | succ y => simpa only [Frame.moreY_eq] using certifies a.2 x y

/-- If a source empties in `k` sweeps, a continuing instruction
leaves at most `k-1` sweeps. This rules out false stops even on an
infinite counter computation. -/
theorem detects (h : Valid f p) (s : Two.Config Q) (k : Nat) (e : Empty (f.state s) k) :
    Halts (Two.step p) (Two.stopped p) s := by
  induction k generalizing s with
  | zero =>
    by_cases z : Two.stopped p s
    · exact ⟨0,z⟩
    exact False.elim (Nat.not_succ_le_zero _ ((advance h s z).sound 0 e).1)
  | succ k ih =>
    by_cases z : Two.stopped p s
    · exact ⟨0,z⟩
    obtain ⟨n,g⟩ := ih _ ((advance h s z).sound _ e).2
    exact ⟨n+1,g⟩

def install (f : Book Q) (s : Two.Config Q) : Word :=
  Energy.literal (f.state s).write (f.state s).ones

theorem uniform (h : Valid f p) (s : Two.Config Q) :
    (∃i,line source (install f s) i=[]) ↔ Halts (Two.step p) (Two.stopped p) s := by
  rw [Fifo.halt,install,Energy.install]
  constructor
  · rintro ⟨k,e⟩
    exact detects h s k e
  rintro ⟨n,e⟩
  induction n generalizing s with
  | zero => exact halting h s e
  | succ n ih =>
    by_cases z : Two.stopped p s
    · exact halting h s z
    exact (advance h s z).complete (ih _ e)

def audit (r : Two.CM.Table) (f : Book (Two.CM.Label r)) : Bool :=
  (List.finRange (r.length+1)).all fun q => valid f q (Two.CM.program r q)

theorem cm2 (r : Two.CM.Table) {f : Book (Two.CM.Label r)}
    (h : audit r f=true) (s : Two.CM.State) :
    (∃i,line source (install f (Two.CM.start r s)) i=[]) ↔ Two.CM.Terminates r s := by
  have g : Valid f (Two.CM.program r) := by
    intro q
    exact List.all_eq_true.mp h q (by rw [List.finRange,List.mem_ofFn];exact ⟨q,rfl⟩)
  exact (uniform g _).trans ((Two.CM.correct r s).trans (Two.CM.partialRun r s))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Arrival
