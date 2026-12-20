import Rule30.BobbinLogicReturnCyclerMix

/-! A fixed pulse repeated for each operand. The command pairs are
written one pass before use. Only one pair of delayed words is
installed per bit, independently of the evolving register. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Mix
open Drift (Sends)
open Action (rep)
set_option Elab.async false
set_option maxRecDepth 18000

def pulse (k : Nat) := rep Doubler.middle k
def driver (k : Nat) := rep (0::Doubler.middle.dropLast) k
def delay (k s : Nat) := Drift.convert (pulse k) (pulse k) (rep [1] s)

theorem emitAfter (k s : Nat) :
    Sends (pulse (k+1)) (delay k s) (pulse (k+1)) (rep Doubler.unit s) := by
  have g := Drift.realizes (pulse k) (pulse k) (rep [1] s) rfl
  rw [pulse,Action.rep.back]
  exact g.thenRun (Scale.copies Doubler.core s)

/-- Instructions are stored with the last requested command outermost. -/
def surround (k : Nat) (b : Bool) (v : Tape) :=
  delay k (address b).val ++ v ++ delay k (5-(address b).val)

def body : List Bool → List Bool → Tape
  | [], w => bank w
  | b::bs, w => surround bs.length b (body bs w)

def execute : List Bool → List Bool → List Bool
  | [], w => applyTo false w
  | b::bs, w => step b (execute bs w)

theorem prepare (b : Bool) (bs w : List Bool)
    (h : Sends (pulse (bs.length+1)) (body bs w) (pulse (bs.length+1))
      (bank (execute bs w))) :
    Sends (pulse (bs.length+1)) (body (b::bs) w) (pulse (bs.length+1))
      (west b ++ bank (execute bs w) ++ east b) :=
  ((emitAfter bs.length (address b).val).join h).join
    (emitAfter bs.length (5-(address b).val))

theorem evaluate (bs w : List Bool) :
    Sends (pulse (bs.length+1)) (body bs w) (pulse (bs.length+1))
      (bank (execute bs w)) := by
  induction bs with
  | nil => exact parallel false w
  | cons b bs ih =>
    rw [List.length_cons,pulse,Action.rep.back]
    exact (prepare b bs w ih).thenRun (advance b (execute bs w))

theorem closes (k : Nat) :
    0::pulse k=driver k++[0] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pulse,driver,Action.rep.back,Action.rep.back,←List.cons_append]
    rw [pulse,driver] at ih
    rw [ih,List.append_assoc,List.append_assoc]
    rfl

theorem lengths (k : Nat) :
    (driver k).length=87*k ∧ (pulse k).length=87*k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [driver,pulse,rep,rep,List.length_append,List.length_append]
    rw [driver,pulse] at ih
    rw [ih.1,ih.2,show (0::Doubler.middle.dropLast).length=87 from rfl,
      show Doubler.middle.length=87 from rfl]
    constructor <;> omega

def setup (k : Nat) (v : Tape) := Drift.convert (driver k) (pulse k) v

theorem stage {x y : Tape} {k : Nat} (v : Tape)
    (e : Sends (pulse k) x (pulse k) y) :
    turns ⟨0,setup k v++x⟩ (87*k)=⟨0,v++y⟩ := by
  have g : Sends (driver k) (setup k v) (pulse k) v :=
    Drift.realizes _ _ _ ((lengths k).1.trans (lengths k).2.symm)
  have a := g.join e
  have z := Scale.closes (p:=0) (q:=0) (a:=setup k v++x) (i:=driver k)
    (by rw [a.1,closes])
  rw [(lengths k).1,a.2] at z
  exact z

def input (bs w : List Bool) (v : Tape) :=
  Energy.literal 0 (setup (bs.length+1) v++body bs w)

theorem binary (bs w : List Bool) (v : Tape) :
    let x := input bs w v
    Fifo.read x (stamp x (87*(bs.length+1)))=⟨0,v++bank (execute bs w)⟩ := by
  dsimp only
  rw [Fifo.exact,input,Energy.install]
  exact stage v (evaluate bs w)

theorem readout (bs w : List Bool) (v : Tape) :
    let x := input bs w (Doubler.setup [0] v)
    Fifo.read x (stamp x (87*(bs.length+1)+87))=Doubler.state v (readCount (execute bs w)) := by
  dsimp only
  rw [Fifo.exact,turns.add,←Fifo.exact,binary]
  have g := (Doubler.supplied [0] v).join (finish (execute bs w))
  have z := Scale.closes (p:=0) (q:=0)
    (a:=Doubler.setup [0] v++bank (execute bs w)) (i:=Doubler.frames [0])
    (by rw [g.1];rfl)
  rw [g.2,show (Doubler.frames [0]).length=87 by rfl] at z
  exact z

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Mix
