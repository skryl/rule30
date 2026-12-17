import Rule30.TrackQuorumSubsetFreeze
import Rule30.TrackQuorumBankResult

/-! Replace the retained history of the one-site detector by a
representative key. The output uses the tick for extensive external
replay. All earlier raw readings are reproduced exactly. This is a
bound on persistent information, not on transition time or workspace. -/
namespace Rule30.TrackQuorum.Subset
open DoubleRelay.Bobbin
open TrackLyric.West
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

def source := Track.Fixed.source

def append (t : Nat) (a : State) (b : Bool) : Stream :=
  fun j => if j=t then b else read a j

def output (t : Nat) (a : State) (b : Bool) := Bank.direct source (append t a b) t

def pulse (f : Stream) (t : Nat) := output t (register f t) (f t)

def east (t : Nat) (a : State) := (Bank.restore source (read a) t).2

def predicted (t : Nat) : State → Bool
  | none => false
  | some b => Bank.direct source (signal b) t

variable {a : State} {k : Key} {t : Nat}

theorem neighbor (h : Valid k t a) :
    east t a=run (Track.Fixed.encoding.row (tape k)) t 1 := by
  rw [east,Bank.back source h.prior]
  exact Bank.raw source (tape k) Bank.fixedPath t 0

theorem same (h : Valid k t a) :
    output t a (signal k t)=Bank.detect source (Bank.input (signal k) t) := by
  rw [output,Bank.finiteInput]
  apply Bank.usable
  intro i l
  rw [append]
  split
  · rename_i b;rw [b]
  exact h.prior i (by omega)

theorem guard (t : Nat) (a : State) (b : Bool) (h : output t a b=true) :
    output t a (!b)=false := by
  rw [output,←Bank.finiteInput] at h ⊢
  apply Bank.catches _ _ h
  · intro i l
    rw [append,append,if_neg (by omega),if_neg (by omega)]
  simp [append]

theorem firstLetter (k : Key) : ∃u,tape k=true::u :=
  Clock.firstBit (Weave.Counter.Small.symbols Universal.size)
    (Weave.Counter.Small.machine Universal.program)
    (Weave.Counter.Small.input (Track.Fixed.start (amount k)))

theorem trueTime (h : Bank.detect source (Bank.input (signal k) t)=true) :
    stop k≤t := by
  have a := (Bank.equivalent Track.Fixed.P (tape k) (firstLetter k) t).mp h
  by_cases l : stop k≤t
  · exact l
  have e : Bank.sameUntil source (tape k) (Dense.extend (tape k)) t := by
    intro i v
    exact (Dense.agree source (tape k) i 0 (by unfold stop at l;unfold source;omega)).symm
  have s := Bank.installed a e
  exact False.elim (Nat.ne_of_lt (Dense.extra Dense.fixed (tape k)).1 (congrArg List.length s))

/-- On a legal input the final guard catches a changed sample,
but the history already determines whether the report is due. -/
theorem prior (h : Valid k t a) : predicted t a=output t a (signal k t) := by
  rw [same h]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro b
    cases a with
    | none => contradiction
    | some u =>
      rw [predicted,←Bank.finiteInput] at b
      have a := (Bank.equivalent Track.Fixed.P (tape u) (firstLetter u) t).mp b
      have e := Bank.installed (v:=tape k) a h.prior
      have f : signal u=signal k :=
        congrArg (fun w => DFA.column (Track.Fixed.encoding.row w)) e
      rwa [←f]
  intro b
  obtain ⟨u,rfl,c⟩ := resolved h (trueTime b)
  have g : signal u=signal k :=
    congrArg (fun w => DFA.column (Track.Fixed.encoding.row w)) c
  rwa [predicted,g,←Bank.finiteInput]

theorem event (p : Two.CM.Table) (x y t : Nat) :
    let f := DFA.column (Half.board p x y)
    pulse f t=Bank.detect source (Bank.input f t) := by
  dsimp only
  rw [←expand]
  exact same (invariant ..)

theorem fixedCM (p : Two.CM.Table) (x y : Nat) :
    let f := DFA.column (Half.board p x y)
    (∃t,pulse f t=true) ↔ Two.CM.Terminates p ⟨0,x,y⟩ := by
  dsimp only
  refine Iff.trans ?_ (Bank.fixedDirect p ⟨0,x,y⟩)
  exact exists_congr fun t => Iff.of_eq (congrArg (·=true) (event p x y t))

theorem openingCM (p : Two.CM.Table) (x y t : Nat)
    (h : pulse (DFA.column (Half.board p x y)) t=true) :
    let w := Half.tape p x y
    (∃j,opening source w j t ∧ line source w j=[]) ∧
    (∀u,pulse (DFA.column (Half.board p x y)) u=true → t=u) := by
  rw [event] at h
  have e : ∃u, Half.tape p x y=true::u :=
    Clock.firstBit (Weave.Counter.Small.symbols Universal.size)
      (Weave.Counter.Small.machine Universal.program)
      (Weave.Counter.Small.input (Track.Fixed.start
        (Universal.number (Two.CM.program p) (Two.CM.start p ⟨0,x,y⟩))))
  obtain ⟨g,b⟩ := Bank.terminal Track.Fixed.P (Half.tape p x y) e t h
  refine ⟨g,fun u a => b u ?_⟩
  rw [event] at a
  exact a

end Rule30.TrackQuorum.Subset
