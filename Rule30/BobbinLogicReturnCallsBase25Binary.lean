import Rule30.BobbinLogicReturnCallsBase25Machine
import Rule30.BobbinLogicReturnSampleResult

/-! The finite table check is sufficient for arbitrary run lengths.
The five-rule binary tape is installed once. Its exhaustion is
equivalent to reaching two empty stacks in the transducer. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Base25.Switch
open HiddenTile.Ivy.Fifo (Word line)
open Tail (Program)
set_option Elab.async false
set_option maxRecDepth 24000

theorem positive {x : Word} (h : x≠[]) : 0<code x := by
  cases x with
  | nil => contradiction
  | cons b x => cases b <;> simp [code,weight]

theorem frontLive (c : Program) {x : Word} (y : Word) (h : x≠[]) :
    (board c x y).ones≠[] := by
  have g := positive h
  cases k : code x with
  | zero => omega
  | succ n =>
    rw [board,k,loaded,turn]
    exact List.cons_ne_nil _ _

theorem pendingLive (c : Program) {y : Word} (h : y≠[]) :
    (board c [] y).ones≠[] := by
  have g := positive (x:=y.reverse) (by simpa)
  cases k : code y.reverse with
  | zero => omega
  | succ n =>
    rw [board,k,loaded,turn]
    change (send 0 (c.middle++(2::Reel.ticks 2 n)++c.last)).ones≠[]
    rw [List.append_assoc,send.append,List.cons_append,send.cons]
    simp [pre,put]

variable {σ : Type} (M : Machine σ) (D : Table σ)

theorem empty (r : Row σ) : (checkpoint D r).ones=[] ↔ done r := by
  rw [checkpoint]
  split
  · rename_i g
    exact iff_of_true rfl g
  rename_i g
  refine iff_of_false ?_ g
  by_cases a : r.front=[]
  · have f : r.pending≠[] := fun t => g ⟨a,t⟩
    rw [beginAt,a]
    exact pendingLive _ f
  exact frontLive _ _ a

def tape (r : Row σ) :=
  Energy.literal 0 (loaded (D.entry r.state r.pending.isEmpty)
    (code r.front) (code r.pending.reverse)).ones

theorem installed (r : Row σ) : turns (scan 0 (tape D r)) 1=beginAt D r := by
  rw [tape,Energy.install]
  rfl

variable (h : Closed M D)
include h

theorem stages (r : Row σ) (t : Nat) :
    ∃n,t≤n ∧ turns (scan 0 (tape D r)) n=checkpoint D (runAt M r t) := by
  induction t with
  | zero =>
    obtain ⟨k,g⟩ := settle M D h r
    exact ⟨1+k,Nat.zero_le _,by rw [turns.add,installed,g,runAt]⟩
  | succ t ih =>
    obtain ⟨n,a,q⟩ := ih
    obtain ⟨k,b,g⟩ := execute M D h (runAt M r t)
    exact ⟨n+k,by omega,by rw [turns.add,q,g,runAt]⟩

theorem binary (r : Row σ) (t : Nat) :
    ∃n,t≤n ∧ Fifo.read (tape D r) (stamp (tape D r) n)=checkpoint D (runAt M r t) := by
  obtain ⟨n,a,g⟩ := stages M D h r t
  exact ⟨n,a,by rw [Fifo.exact,g]⟩

theorem exhaustion (r : Row σ) :
    (∃t,line Bobbin.source (tape D r) t=[]) ↔ ∃t,done (runAt M r t) := by
  rw [Fifo.halt]
  constructor
  · rintro ⟨k,g⟩
    obtain ⟨n,a,q⟩ := stages M D h r k
    have j := Sample.eventually g (n-k)
    rw [Nat.add_sub_of_le a,q,empty] at j
    exact ⟨k,j⟩
  rintro ⟨k,g⟩
  obtain ⟨n,_,q⟩ := stages M D h r k
  exact ⟨n,by rw [q,empty];exact g⟩

omit h in
theorem verified {states : List σ} (all : ∀i,i∈states) (ok : check M D states=true)
    (r : Row σ) :
    (∃t,line Bobbin.source (tape D r) t=[]) ↔ ∃t,done (runAt M r t) :=
  exhaustion M D (checked M D all ok) r

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Base25.Switch
