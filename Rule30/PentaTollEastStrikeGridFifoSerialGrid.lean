import Rule30.PentaTollEastStrikeGridFifoSerialSlice
import Rule30.PentaTollEastStrikeGridFifoRelayFamily

/-! The working half-row is a word between the packet and a moving
rightmost one. For one fixed ternary table, three literal constants
and a fixed Boolean gate specify a serial transducer on whole words.
No orbit observation, command number or previous row is a source input. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Grid
open Relay (Rule Instruction)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 750

def program (f : Rule) : Relay.Program := fun _ => f
theorem repeats (f : Rule) : Controller.Repeats (program f) 0 1 := ⟨by decide,fun _ _ => rfl⟩

def data (w : Word) := w.tail++[true]
def payload (w : Word) := w.headD false::data w

def reencode (c : Encoding) : Encoding :=
  {c with start := fun w => c.start (payload w),data := fun w => c.data (payload w)}

theorem pre (c : Encoding) (w : Word) : (reencode c).row w = c.row (payload w) := rfl

def encoding (f : Rule) := reencode (Relay.family (program f) 0 1)

def seed (f : Rule) (w : Word) := (encoding f).row w
def label (w : Word) := Block.packet none (some (w.headD false))
def packet (w : Word) :=
  List.ofFn fun j : Fin 8 => (Two.Feedback.Five.packet (label w)).testBit j.val
def initial (w : Word) := packet w++data w

def west (c : Instruction) :=
  List.ofFn fun i : Fin 524288 => Relay.stage c (fun _ => false) (-524288+i.val)

def stage (c : Instruction) := Window.pass (west c)
def machine (f : Rule) : Machine :=
  ((stage .arm).thenDo (stage .collect)).thenDo (stage (.gate f))

def raw (f : Rule) (w : Word) (k : Nat) := run (seed f w) (524288*k)

variable {f : Rule} {w : Word} {k : Nat}

theorem mounted (f : Rule) (w : Word) :
    seed f w=(Relay.install (program f) 0 1 (some (w.headD false))).row (data w) :=
  by rw [seed,encoding,pre,payload,Relay.realized (repeats f)]

theorem shared (f : Rule) (w v : Word) (j : Int) (l : j<0) :
    seed f w j=seed f v j := by
  rw [seed,seed,encoding,pre,pre]
  exact Relay.west (repeats f) (payload w) (payload v) j l

theorem literal (f : Rule) (w : Word) (j : Int) (l : 8≤j) :
    seed f w j=(data w)[(j-8).toNat]?.getD false := by
  rw [mounted,Relay.east (repeats f) _ _ _ l]

theorem difference (f : Rule) (w : Word) (j : Int) :
    seed f (false::w) j≠seed f (true::w) j ↔ j=7 := by
  rw [mounted,mounted]
  exact Relay.difference (repeats _) _ _

theorem size (w : Word) : (initial w).length=9+w.tail.length := by
  simp [initial,packet,data]
  omega

theorem ofFn {n : Nat} {x : Row} {r : Int} {g : Fin n → Bool}
    (h : ∀i,∀l : i<n,x (r+i)=g ⟨i,l⟩) : Window.Slice x r (List.ofFn g) := by
  intro i l
  rw [List.getElem_ofFn]
  exact h _ _

theorem installed (f : Rule) (w : Word) : Window.Tape (seed f w) (initial w) := by
  constructor
  · apply Window.Slice.join (w:=packet w) (v:=data w)
    · rw [mounted,packet]
      apply ofFn
      intro i l
      rw [Int.zero_add]
      exact Stem.sample (Relay.seed (repeats f) (some (w.headD false)) (data w)) i l
    intro i l
    rw [packet,List.length_ofFn,Int.zero_add,literal _ _ _ (by omega),
      show (↑(8:Nat)+(i:Int)-8).toNat=i by omega,List.getElem?_eq_getElem l]
    rfl
  intro i l
  rw [size] at l ⊢
  rw [literal _ _ _ (by omega),data,List.getElem?_append_right (by omega)]
  by_cases z : i=↑(9+w.tail.length:Nat)-1
  · rw [show (i-8).toNat-w.tail.length=0 by omega,decide_eq_true z];rfl
  rw [decide_eq_false z,List.getElem?_eq_none (by rw [List.length_cons,List.length_nil];omega)]
  rfl

theorem width (c : Instruction) : (west c).length=524288 := List.length_ofFn

theorem prefixAt (f : Rule) (w : Word) (k : Nat) :
    Window.Slice (raw f w k) (-524288) (west (Relay.plan (program f) k)) := by
  rw [raw,mounted]
  have a := (Relay.runs (Relay.seed (repeats f) (some (w.headD false)) (data w)) k).base
  have b := Relay.controller.stock (Relay.plan (program f)) k 1
  rw [show 524288*1=524288 by decide] at b
  rw [west]
  apply ofFn
  intro i l
  rw [a _ (by omega)]
  exact b _ (by omega) (by omega)

theorem next {v : Word} (e : Window.Tape (raw f w k) v) :
    Window.Tape (raw f w (k+1)) ((stage (Relay.plan (program f) k)).step v) := by
  have z := e.advance (w:=west (Relay.plan (program f) k)) (by rw [width];exact prefixAt _ _ _)
  rw [width,raw,←run_add,←Nat.mul_succ] at z
  exact z

theorem turn {v : Word} (e : Window.Tape (raw f w (3*k)) v) :
    Window.Tape (raw f w (3*(k+1))) ((machine f).step v) := by
  have a : Relay.plan (program f) (3*k)=.arm := by
    rw [Relay.plan,if_pos (by omega)]
  have b : Relay.plan (program f) (3*k+1)=.collect := by
    rw [Relay.plan,if_neg (by omega),if_pos (by omega)]
  have c : Relay.plan (program f) (3*k+2)=.gate f := by
    rw [Relay.plan,if_neg (by omega),if_neg (by omega)];rfl
  have d := next (next (next e))
  rw [a,b,c] at d
  rw [machine,Machine.composed,Machine.composed,show 3*(k+1)=3*k+2+1 by omega]
  exact d

def tape (f : Rule) (w : Word) := iterateSource (machine f).step (initial w)
def row (f : Rule) (w : Word) (k : Nat) := raw f w (3*k)

theorem more (f : Rule) (w : Word) (k : Nat) :
    tape f w (k+1)=(machine f).step (tape f w k) := by
  suffices h : ∀q,iterateSource (machine f).step q (k+1)=
      (machine f).step (iterateSource (machine f).step q k) from h _
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih => exact fun _ => ih _

theorem physical (f : Rule) (w : Word) (k : Nat) :
    Window.Tape (row f w k) (tape f w k) := by
  induction k with
  | zero => exact installed f w
  | succ k ih => rw [more];exact turn ih

theorem length (f : Rule) (w : Word) (k : Nat) :
    (tape f w k).length=9+w.tail.length+1572864*k := by
  have z := (installed f w).moves (k:=524288*(3*k)) (physical f w k)
  rw [size] at z
  omega

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Grid
