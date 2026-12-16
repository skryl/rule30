import Rule30.DoubleRelayBobbinTrackRetrySparseSingleRun

/-! Arithmetic update without the panel-period factor or separate
word, edge, mode or command count. At most two comparisons of the
same input pair are required. Only one after the first pass. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse.Single
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column)
set_option Elab.async false

variable (p : CTS.Program) (g : Nat)
local notation "Q" => Queue.panel p

def compare (n t : Nat) (b : Bool × Bool) : Option Bool :=
  let m := phase (3*n) t
  if b.1 ^^ expected p g (3*n+1) m then some true
  else if b.2 ^^ expected p g (3*n+2) m then some false else none

def write (n t : Nat) (h : Option Bool) :=
  2^(Reader.width (t/2^(3*n)))*Reader.payload (Reader.register p) (3*n) h

def full (n t : Nat) (b : Bool × Bool) :=
  let h := compare p g n t b
  (h,t+Reader.stride (3*n) h+2^(3*n)*write p n t h)

def trial (n t : Nat) (b : Bool × Bool) :=
  let l := t%2^(3*n)
  match compare p g n l b with
  | none => full p g n t b
  | some c =>
    let h := some c
    (h,l+Reader.stride (3*n) h+2^(3*(n+1))*(t/2^(3*n)+write p n t h))

def step (t : Nat) (b : Bool × Bool) :=
  let n := address t
  if passed t then full p g n t b else trial p g n t b

theorem sample (n t : Nat) (b : Bool × Bool) :
    trit p g n b ((Q).P*t)=compare p g n t b := by
  rw [formula]
  simp only [Nat.mul_div_cancel_left _ (show 0<(Q).P from (Q).e.positive (Q).i)]
  rfl

theorem contribution (n t : Nat) (h : Option Bool) :
    2^(if h.isNone then (late p n t).edge+3 else (late p n t).edge)*
      Reader.payload (Reader.register p) (3*n) h=2^(3*n)*write p n t h := by
  cases h
  · simp [write,Reader.payload]
  simp only [late,Option.isNone,Bool.false_eq_true,if_false,write,Nat.pow_add,Nat.mul_assoc]

theorem full_run (n t : Nat) (b : Bool × Bool) :
    let y := runStep p g n b (late p n t)
    (y.1,save p (n+1) y.2)=full p g n t b := by
  simp only [runStep,save,cursor,Reader.move,contribution]
  rw [show (late p n t).nominal=(Q).P*t by rfl,sample,←Nat.mul_add,
    Nat.mul_div_cancel_left _ (show 0<(Q).P from (Q).e.positive (Q).i),←Nat.add_assoc]
  rfl

theorem trial_run (n t : Nat) (b : Bool × Bool) :
    provisional p g n t b=trial p g n t b := by
  rw [provisional,trial]
  simp only [Sparse.turn,show (early p n t).base=(Q).P*(t%2^(3*n)) by rfl,sample]
  cases y : compare p g n (t%2^(3*n)) b
  · rw [convert]
    exact full_run p g n t b
  simp only [save,credit,charge,early,←Nat.mul_add,
    Nat.mul_div_cancel_left _ (show 0<(Q).P from (Q).e.positive (Q).i)]
  rfl

theorem exact (t : Nat) (b : Bool × Bool) : step p g t b=turn p g t b := by
  simp only [step,turn,load]
  split
  · exact (full_run p g _ _ _).symm
  exact (trial_run p g _ _ _).symm

variable (w : Word)
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => trace g X

theorem unbranched (n : Nat) :
    let t := record p g w n
    trial p g n t (pair p g n F)=step p g t (pair p g n F) := by
  dsimp only
  rw [exact,←trial_run]
  exact equivalent p g w n

def next (C : Column) (t : Nat) := step p g t (pair p g (address t) C)

def memory (C : Column) : Nat → Nat
  | 0 => 0
  | n+1 => (next p g C (memory C n)).2

def output (C : Column) (n : Nat) := (next p g C (memory p g C n)).1

theorem learned (n : Nat) : memory p g F n=record p g w n := by
  induction n with
  | zero => simp [memory,record,reg,zero,save,credit]
  | succ n ih =>
    rw [memory,ih,next,exact,transition]

theorem addressed (n : Nat) : address (memory p g F n)=n :=
  (learned p g w n).symm ▸ (unpack p g w n).1

theorem online (n : Nat) : output p g F n=(tape p w n).head? := by
  rw [output,learned,next,exact,transition]

end Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse.Single
