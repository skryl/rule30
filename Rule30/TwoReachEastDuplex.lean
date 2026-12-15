import Rule30.TwoReachEastColumn

/-!
Multiplex two independent streams. Ten copies of a data command
are neutral on all five states. The next slot performs the
program command. At every block boundary the entire accumulated
control state equals that of the program alone.
-/
namespace Rule30.Two.Reach.East.Duplex
open Feedback.Five
open Feedback.Five.Serial (Input words)
open First.Dense (row drop)
open Column (east bias)
open Archive (send)

/-- Raw source multiplexing, without reading the packet state. -/
def stream (a f : Input) : Input := fun i =>
  if i%11<10 then a (i/11) else f (i/11)

def chunk (u b : Bool) : List Bool := List.replicate 10 u ++ [b]

theorem identity (s : State) (u b : Bool) :
    eval (chunk u b) s=act b s := by decide +revert +kernel

theorem front (a f : Input) (n : Nat) : stream a f (11*n)=a n := by
  rw [stream,if_pos (by omega),show 11*n/11=n by omega]

theorem command (a f : Input) (n : Nat) : stream a f (11*n+10)=f n := by
  rw [stream,if_neg (by omega),show (11*n+10)/11=n by omega]

theorem one (a f : Input) (n : Nat) :
    words (drop (stream a f) (11*n)) 11=chunk (a n) (f n) := by
  apply List.ext_getElem (by rw [First.Dense.words_length];simp [chunk])
  intro i h _
  rw [First.Dense.words_length] at h
  unfold words chunk
  rw [List.getElem_map,List.getElem_range,drop]
  by_cases b : i<10
  · rw [List.getElem_append_left (by simp;exact b),List.getElem_replicate,stream,
      if_pos (by omega),show (11*n+i)/11=n by omega]
  have e : i=10 := by omega
  subst i
  exact command a f n

theorem block (a f : Input) (n : Nat) :
    words (stream a f) (11*(n+1))=words (stream a f) (11*n)++chunk (a n) (f n) := by
  rw [Nat.mul_succ,First.Dense.words_join,one]

theorem control (s : State) (a f : Input) (n : Nat) :
    eval (words (stream a f) (11*n)) s=eval (words f n) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [block,compose,identity,ih,Serial.words_step,compose]
    rfl

theorem physical (s : State) (a f : Input) (n i : Nat) (l : i<8) :
    run (row (stream a f) s) (429*n) (i-198*(n:Int))=
      (packet (eval (words f n) s)).testBit i := by
  have g := First.Dense.bit (stream a f) s (11*n) i l
  rwa [control,show 39*(11*n)=429*n by omega,
    show 18*↑(11*n:Nat)=198*(n:Int) by omega] at g

theorem data_wire (s : State) (a f : Input) (n : Nat) :
    run (row (stream a f) s) (429*n) (-198*(n:Int)-1)=a n := by
  have v := First.Dense.launch (stream a f) s (11*n)
  rwa [front,show 39*(11*n)=429*n by omega,
    show -18*↑(11*n:Nat)= -198*(n:Int) by omega] at v

theorem program_wire (s : State) (a f : Input) (n : Nat) :
    run (row (stream a f) s) (429*n+390) (-198*(n:Int)-181)=f n := by
  have v := First.Dense.launch (stream a f) s (11*n+10)
  rwa [command,show 39*(11*n+10)=429*n+390 by omega,
    show -18*↑(11*n+10:Nat)-1= -198*(n:Int)-181 by omega] at v

def wake (s : State) (a f : Input) (n : Nat) :=
  east (Archive.initial s) (stream a f) (11*n)

def read (s : State) (delay : Nat → Nat) (a f : Input) : Input := fun n =>
  run (row (stream a f) s) (429*n+delay n) (-198*(n:Int)-1+delay n)

theorem formula (s : State) (delay : Nat → Nat) (a f : Input) (n : Nat) :
    read s delay a f n=(a n ^^ bias (wake s a f n) (delay n)) := by
  have h := Column.physical s (fun i => delay (i/11)) (stream a f) (11*n)
  rw [Column.observe,front,show 11*n/11=n by omega,show 39*(11*n)=429*n by omega,
    show -18*↑(11*n:Nat)= -198*(n:Int) by omega] at h
  exact h

theorem causal (s : State) (delay : Nat → Nat) {a b f g : Input} {n : Nat}
    (h : ∀ i, i<n → a i=b i ∧ f i=g i) :
    read s delay a f n=read s delay b g n ↔ a n=b n := by
  have e : ∀ i, i<11*n → stream a f i=stream b g i := by
    intro i l
    obtain ⟨p,q⟩ := h (i/11) (by omega)
    rw [stream,stream,p,q]
  rw [formula,formula,wake,wake,Column.before e,Bool.xor_left_inj]

end Rule30.Two.Reach.East.Duplex
