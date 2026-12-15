import Rule30.DoubleTapePentSerialAddColumn

/-!
Serial increment and addition on words with independently chosen digits.
Each input is read once. Both output words, including the word used by
the later addition, are sampled from the same physical orbit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.SerialAdd.Layout
open Two.Feedback Routing.Op
open Five.Add (Column)
open Five.Add.Word (X Y xBits yBits)
open Five.Guarded (after_after)
set_option Elab.async false

def tape (l : Layout) : Word → Row → Row
  | [],y => y
  | u::w,y => l.supply u (tape l w y)

def Live (l : Layout) (w : Word) (x y : Row) (q : Register) :=
  Five.Held x (l.tape w y) (packet q)

def advance (l : Layout) (n : Nat) (x : Row) :=
  Five.Guarded.after x (l.ticks*n) (l.cells*n)

def inputX (l : Layout) (x : Row) := !l.startX x
def inputY (l : Layout) (x : Row) := !l.startY x
def outX (l : Layout) (x : Row) := l.writeX x (-1)
def outY (l : Layout) (x : Row) := l.writeY x (-1)
def retained (l : Layout) (x : Row) := saved (l.middle x)

def samples (l : Layout) (f : Row → Bool) : Nat → Row → List Bool
  | 0,_ => []
  | n+1,x => f x::samples l f n (l.finish x)

variable {l : Layout} {u : Column} {w v : Word} {x y : Row} {q : Register} {k : Nat}

theorem tape_pins (l : Layout) (w : Word) (e : Pins x k y) :
    Pins (l.tape w x) (l.cells*w.length+k) (l.tape w y) := by
  induction w with
  | nil => simpa only [tape,List.length_nil,Nat.mul_zero,Nat.zero_add] using e
  | cons u w ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (l.cells*w.length),Nat.add_assoc]
    exact l.preserve u ih

theorem tape_append (l : Layout) (v w : Word) (y : Row) :
    l.tape (v++w) y=l.tape v (l.tape w y) := by
  induction v with
  | nil => rfl
  | cons u v ih => rw [List.cons_append,tape,tape,ih]

theorem Live.head (a : l.Live (u::w) x y q) : l.Ready u x (l.tape w y) q := a

theorem Live.tail (a : l.Live (u::w) x y q) : l.Live w (l.finish x) y (next u q) :=
  a.head.trace.done

theorem Live.chain (a : l.Live w x y q) : Five.Held (l.advance w.length x) y (packet (last w q)) := by
  induction w generalizing x q with
  | nil =>
    have e : l.advance 0 x=x := by
      funext j
      simp [advance,Five.Guarded.after,shift,Ruler.origin]
    rw [List.length_nil,e]
    exact a
  | cons u w ih =>
    have e := ih a.tail
    rw [advance,finish,after_after,Nat.add_comm l.ticks,Nat.add_comm l.cells,
      ←Nat.mul_succ,←Nat.mul_succ] at e
    exact e

theorem Live.split (a : l.Live (v++w) x y q) : l.Live w (l.advance v.length x) y (last v q) := by
  rw [Live,tape_append] at a
  exact Live.chain (l:=l) (w:=v) a

theorem Live.column (a : l.Live (v++u::w) x y q) :
    l.Trace u (l.advance v.length x) (l.tape w y) (last v q) :=
  (a.split (v:=v) (w:=u::w)).head.trace

theorem Live.samples (a : l.Live w x y q) :
    l.samples l.inputX w.length x=xBits w ∧
    l.samples l.inputY w.length x=yBits w ∧
    l.samples l.outX w.length x=raised w q ∧
    l.samples l.retained w.length x=raised w q ∧
    l.samples l.outY w.length x=added w q := by
  induction w generalizing x q with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons u w ih =>
    have h := a.head.trace
    obtain ⟨p,r,t,d,z⟩ := ih a.tail
    rw [List.length_cons,Layout.samples,Layout.samples,Layout.samples,Layout.samples,Layout.samples,
      p,r,t,d,z]
    rw [inputX,inputY,outX,outY,retained,h.xBit,h.yBit,h.raised,h.added,h.registers.1,
      Bool.not_not,Bool.not_not]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Live.equations (a : l.Live w x y q) :
    let read := fun f => Five.PairLatch.value (l.samples f w.length x)
    read l.outX+2^w.length*(left (last w q)).toNat=read l.inputX+(left q).toNat ∧
    read l.outY+2^w.length*(right (last w q)).toNat=
      read l.retained+read l.inputY+(right q).toNat := by
  obtain ⟨p,r,t,d,z⟩ := a.samples
  dsimp only
  rw [p,r,t,d,z]
  exact SerialAdd.balance w q

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.SerialAdd.Layout
