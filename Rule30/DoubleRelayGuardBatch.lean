import Rule30.DoubleRelayGuardTape
import Rule30.TwoFiveReceiver

/-!
A packet selects a binary decrement, whose terminal sign is
recaptured in packet form. The same interface suffices for the
next operand. A list of rounds contains no branch answers.
-/
namespace Rule30.Two.Feedback.Five.OutPort
open Control Routing.Op Recurrent

structure Batch where
  enable : State → Bool
  amount : Nat
  width : Nat
  fits : amount<2^width

def gate (x : Row) := Ruler.frame (frame x 10) 2
def receiver (y : Row) := Receiver.pad 11 (Dense.load Receiver.codes y)
def catchAt (x : Row) := frame (Receiver.advance x 11) 5

theorem capture {x y : Row} (v : LeftEq x (receiver y)) :
    Held (catchAt x) y (Receiver.result (x 0)) := by
  obtain ⟨g,s⟩ := Receiver.link (k:=11) (y:=Dense.load Receiver.codes y) v
  have t := Receiver.jump g
  rw [s] at t
  exact t

namespace Batch

def command (b : Batch) (y : Row) :=
  Dense.load (drive b.enable).tape (shield (tape (binary b.amount b.width) (receiver y)))

def act (b : Batch) (s : State) := Receiver.result (b.enable s && decide (b.amount=0))
def after (b : Batch) (x : Row) := catchAt (front (gate x) b.width)
def turns (b : Batch) := 16+b.width
def extra (b : Batch) := 3*(b.width+1)

def Observed (b : Batch) (x : Row) (s : State) : Prop :=
  let u := gate x
  let f := front u b.width
  u 0=b.enable s ∧ u 1=true ∧ opening u b.width=b.amount ∧
    closing u b.width+(u 0).toNat=b.amount+2^b.width*(f 0).toNat ∧
    f 0=(b.enable s && decide (b.amount=0)) ∧ f 1=true

variable {x y : Row} {s : State} {b : Batch}

theorem issue (v : Held x (b.command y) s) :
    Armed (gate x) (binary b.amount b.width) (receiver y) ∧ gate x 0=b.enable s := by
  obtain ⟨g,q,t⟩ := transmit (f:=b.enable)
    (target:=tape (binary b.amount b.width) (receiver y)) v
  exact ⟨⟨g,t⟩,q⟩

theorem advance (v : Held x (b.command y) s) :
    b.Observed x s ∧ Held (b.after x) y (b.act s) := by
  obtain ⟨a,t⟩ := issue v
  obtain ⟨o,_,c⟩ := subtract a b.fits
  obtain ⟨f,g,h⟩ := terminal a b.fits
  rw [t] at g
  refine ⟨⟨t,a.guard,o,c,g,h⟩,?_⟩
  have r := capture f
  rw [g] at r;exact r

theorem time (b : Batch) (x : Row) (i : Int) :
    b.after x i=run x (13*b.turns) (i-6*b.turns-b.extra) := by
  have e : gate x=fun i => run x 132 (i-58) := by
    funext j
    unfold gate Ruler.frame frame
    rw [translate,← run_add,show j+↑(2:Nat)-6*↑(10:Nat)=j-58 by omega]
  rw [after,e]
  unfold catchAt frame Receiver.advance front turns extra
  simp only [translate,← run_add,Int.sub_sub]
  rw [show 132+13*b.width+(11+13*5)=13*(16+b.width) by omega]
  congr 1;omega

end Batch

def compile : List Batch → Row → Row
  | [],y => y
  | b::ds,y => b.command (compile ds y)

def exec : List Batch → State → State
  | [],s => s
  | b::ds,s => exec ds (b.act s)

def cost : List Batch → Nat
  | [] => 0
  | b::ds => b.turns+cost ds
def drift : List Batch → Nat
  | [] => 0
  | b::ds => b.extra+drift ds

def finalRow (ds : List Batch) (x : Row) : Row :=
  fun i => run x (13*cost ds) (i-6*cost ds-drift ds)

def Trace : List Batch → Row → State → Prop
  | [],_,_ => True
  | b::ds,x,s => b.Observed x s ∧ Trace ds (b.after x) (b.act s)

theorem split (b : Batch) (ds : List Batch) (x : Row) :
    finalRow (b::ds) x=finalRow ds (b.after x) := by
  have e : b.after x=fun i => run x (13*b.turns) (i-(6*b.turns+b.extra:Int)) := by
    funext i
    rw [Batch.time];congr 1;omega
  funext i
  rw [e,finalRow,finalRow,translate,← run_add,cost,drift]
  congr 1 <;> omega

theorem chain {x y : Row} {ds : List Batch} {s : State} (v : Held x (compile ds y) s) :
    Trace ds x s ∧ Held (finalRow ds x) y (exec ds s) := by
  induction ds generalizing x s with
  | nil =>
    have e : finalRow [] x=x := by funext i;simp [finalRow,cost,drift,run]
    rw [e];exact ⟨trivial,v⟩
  | cons b ds ih =>
    rw [compile] at v
    obtain ⟨u,h⟩ := Batch.advance v
    obtain ⟨p,t⟩ := ih h
    rw [split];exact ⟨⟨u,p⟩,t⟩

end Rule30.Two.Feedback.Five.OutPort
