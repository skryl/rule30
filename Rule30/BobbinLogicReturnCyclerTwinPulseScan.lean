import Rule30.BobbinLogicEnergyResult
import Rule30.BobbinLogicReel

/-! An arbitrary list of independent counts, consumed until a nonzero
residue. The unexamined suffix survives in the same source queue. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse.Scan
open Action (act rep)
open HiddenTile.Ivy.Fifo (Word line)
open Reel (ticks)
set_option Elab.async false

/-- False represents high label 1 and true represents high label 3. -/
def label (x : Bool) : Digit := if x then 3 else 1
def wire (w : Word) : Tape := w.map label
def votes (n : Nat) : Word := List.replicate n true

def packet (x : Bool) : Word :=
  if x then [false] else [true,true,true,false,true,true]

def delay (w : Word) : Word := w.flatMap packet

/-- The five extra votes disappear on the second sweep.
Their preimage separates the next count from the delayed suffix. -/
def queue : List Nat → Word
  | [] => []
  | n::ns => delay (delay (queue ns) ++ votes 5) ++ votes n

def paint (q : Digit) (x : Bool) := if x then q+2 else q

theorem wireJoin (v w : Word) : wire (v++w)=wire v++wire w := List.map_append

theorem tickMap (d : Digit) (n : Nat) : ticks d n=List.replicate n d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change d::ticks d n=_
    rw [ih,List.replicate_succ]

theorem count (n : Nat) : wire (votes n)=Drift.shifts n := by
  simp [wire,votes,Drift.shifts,label]

theorem issue (q : Digit) (w : Word) :
    send q (wire (delay w))=⟨q,w.map (paint q)⟩ := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have h : send q (wire (packet x))=⟨q,[paint q x]⟩ := by
      exact (show ∀p : Digit,∀b : Bool, send p (wire (packet b))=⟨p,[paint p b]⟩ by
        decide +kernel) q x
    rw [delay,List.flatMap_cons,←delay,wireJoin,send.append,h,ih]
    rfl

theorem opens (w : Word) : send 1 (wire (delay w))=⟨1,wire w⟩ := by
  rw [issue,show paint 1=label by funext b; cases b <;> rfl]
  rfl

theorem headRun (q : Digit) (y : Nat) : send q (ticks 2 y)=⟨q,ticks (q+1) y⟩ := by
  induction y with
  | zero => rfl
  | succ y ih =>
    change send q (2::ticks 2 y)=_
    rw [send.cons]
    change pre [q+1] (send q (ticks 2 y))=_
    rw [ih];rfl

def initial (y : Nat) (ns : List Nat) : State := ⟨1,ticks 2 (y+1) ++ wire (queue ns)⟩

def middle (y n : Nat) (ns : List Nat) : State :=
  ⟨1+phase n,ticks 2 (y+1) ++ wire (delay (queue ns) ++ votes 5)⟩

def result (q : Digit) (y : Nat) (w : Word) : State :=
  ⟨q,ticks (q+1) (y+1) ++ w.map (paint q)⟩

theorem first (y n : Nat) (ns : List Nat) :
    turn (initial y (n::ns))=middle y n ns := by
  rw [turn,initial,queue,wireJoin,send.append,headRun,send.append,opens,count,Drift.moved]
  simp only [pre,List.append_nil]
  rfl

theorem second (y n : Nat) (ns : List Nat) :
    turn (middle y n ns)=result (1+phase n) y (queue ns) := by
  rw [turn,middle,wireJoin,send.append,headRun,send.append,issue,count,Drift.moved]
  simp only [pre,List.append_nil,show ∀q : Digit,q+phase 5=q by decide]
  rfl

theorem step (y n : Nat) (ns : List Nat) :
    turns (initial y (n::ns)) 2=result (1+phase n) y (queue ns) :=
  (congrArg turn (first y n ns)).trans (second y n ns)

theorem quiet (y n : Nat) (ns : List Nat) (h : phase n=0) :
    turns (initial y (n::ns)) 2=initial y ns := by
  rw [step,h,result,show (1:Digit)+0=1 from rfl,
    show paint 1=label by funext b; cases b <;> rfl]
  rfl

def silent (p : List Nat) := ∀a∈p,phase a=0

theorem through (y : Nat) (p ns : List Nat) (h : silent p) :
    turns (initial y (p++ns)) (2*p.length)=initial y ns := by
  induction p with
  | nil => rfl
  | cons n p ih =>
    rw [List.cons_append,List.length_cons,Nat.mul_succ,Nat.add_comm,turns.add,
      quiet _ _ _ (h _ (by simp))]
    exact ih (fun a i => h a (List.mem_cons_of_mem _ i))

theorem readCount (y n : Nat) (p ns : List Nat) (h : silent p) :
    turns (initial y (p++n::ns)) (2*p.length+2)=result (1+phase n) y (queue ns) := by
  rw [turns.add,through _ _ _ h,step]

def literal (y : Nat) (ns : List Nat) := Energy.literal 1 (initial y ns).ones

theorem install (y : Nat) (ns : List Nat) : scan 0 (literal y ns)=initial y ns :=
  Energy.install _ _

theorem sourceStep (y n : Nat) (p ns : List Nat) (h : silent p) :
    let w := literal y (p++n::ns)
    read w (stamp w (2*p.length+2))=result (1+phase n) y (queue ns) := by
  dsimp only
  rw [Fifo.exact,install,readCount _ _ _ _ h]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse.Scan
