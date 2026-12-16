import Rule30.DoubleRelayBobbinWeaveCounterCell
import Rule30.DoubleRelayBobbinTrackTypes

/-! The sole table for a given two-counter program. The decisions
below use only the old cell and the one bit supplied by the pass. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Counter
set_option Elab.async false
variable {Q : Type}

def kind (p : Program Q) (c : Cell Q) : Track.Kind :=
  match c.phase with
  | .start => if stopping p c.pc then .halt else .localStep
  | .split => .prefix
  | _ => .broadcast

def flag (p : Program Q) (c : Cell Q) : Bool :=
  match c.phase with
  | .start => false
  | .check => c.first && pick (order p c.pc) c
  | .split => c.active
  | .feed => pick (order p c.pc) c && c.digit
  | .finish => c.middle && c.digit

def output (p : Program Q) (b : Bool) (c : Cell Q) : List (Cell Q) :=
  match c.phase with
  | .start => if stopping p c.pc then [] else double c
  | .check => [check (order p c.pc) b c]
  | .split => [scatter b c]
  | .feed => [feed (order p c.pc) b c]
  | .finish => [finish (order p c.pc) b c]

def controller (p : Program Q) : Track.Controller (Cell Q) :=
  ⟨kind p,flag p,output p⟩

theorem nonempty (p : Program Q) (x : Cell Q) (b : Bool)
    (h : (controller p).kind x≠.halt) : (controller p).output b x≠[] := by
  cases a : x.phase <;> cases z : stopping p x.pc <;>
    simp [controller,kind,output,a,z,double] at *

theorem present (s : Two.Config Q) (k : Nat) : encode s k≠[] := by
  rw [encode,pack,←List.length_pos_iff,Index.array_length]
  exact positive k

theorem firstFlag (p : Program Q) (s : Two.Config Q) (k i : Nat) (e : Room s k) :
    (controller p).flag (checked s k i)=
      (decide (i=0) && decide (chosen (order p s.pc) s=0)) := by
  let o := order p s.pc
  have q : pick o (checked s k i)=label k (chosen o s) i := by
    rw [pick,chosen];cases o.useX <;> rfl
  change (decide (i=0) && pick o (checked s k i))=_
  rw [q]
  by_cases g : i=0
  · subst i
    have u := chosenRoom o s k e
    have h : address k (chosen o s)=0 ↔ chosen o s=0 :=
      Index.zero _ _ (by change chosen o s<width k;omega)
    rw [label]
    congr 1
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,eq_comm,h]
  simp [g]

theorem startDigits (o : Order Q) (s : Two.Config Q) (k i : Nat)
    (h : jump o s=false) :
    check o (decide (chosen o s=0)) (checked s k i)=pending o s k 0 i := by
  rw [check,←jump,h,if_neg (by decide)]
  have a : summary o s k 0 i=Index.init := by
    rw [summary];split <;> rfl
  rw [pending,Index.active_zero,a]
  rfl

theorem jumpZero (o : Order Q) (s : Two.Config Q) (k i : Nat)
    (h : jump o s=true) :
    check o (decide (chosen o s=0)) (checked s k i)=origin (execute o s) k i := by
  rw [check,←jump,if_pos h,execute,if_pos h]
  rfl

theorem digitFound (o : Order Q) (s : Two.Config Q) (k d i : Nat) :
    scatter (!(i.testBit d)) (pending o s k d i)=digit o s k d i := by
  simp [scatter,pending,digit,Index.active_next]

theorem selectFlag (p : Program Q) (s : Two.Config Q) (k d i : Nat) :
    let o := order p s.pc
    let j := address k (chosen o s)
    (controller p).flag (digit o s k d i)=(decide (i=j) && j.testBit d) := by
  let o := order p s.pc
  let j := address k (chosen o s)
  have q : pick o (digit o s k d i)=decide (i=j) := by
    dsimp only [j]
    rw [pick,chosen];cases o.useX <;> rfl
  change (pick o (digit o s k d i) && i.testBit d)=(decide (i=j) && j.testBit d)
  rw [q]
  by_cases h : i=j <;> simp [h]

theorem acceptedDigit (o : Order Q) (s : Two.Config Q) (k d i : Nat) :
    feed o ((address k (chosen o s)).testBit d) (digit o s k d i)=compared o s k d i := by
  cases h : o.down <;> simp [feed,digit,compared,pending,summary,h,Index.run]

theorem lastFlag (p : Program Q) (s : Two.Config Q) (k d i : Nat) (l : d<k+1) :
    (controller p).flag (compared (order p s.pc) s k d i)=
      (decide (i=2^k) && decide (d=k)) := by
  change (decide (i=2^k) && i.testBit d)=_
  by_cases h : i=2^k
  · subst i;rw [Index.last k d l]
  simp [h]

theorem loop (o : Order Q) (s : Two.Config Q) (k d i : Nat) :
    finish o false (compared o s k d i)=pending o s k (d+1) i := by
  rfl

theorem accepted (o : Order Q) (s : Two.Config Q) (k i : Nat)
    (e : Room s k) (h : jump o s=false) (l : i<width k) :
    Index.accept (summary o s k (k+1) i)=label k (target o s) i := by
  have u := chosenRoom o s k e
  rw [summary,target]
  cases d : o.down
  · exact Index.inc _ _ i u l
  have z : 0<chosen o s := by
    simp [jump,d] at h
    omega
  exact Index.dec _ _ i (by change chosen o s<width k;omega) z l

theorem completed (o : Order Q) (s : Two.Config Q) (k i : Nat)
    (e : Room s k) (h : jump o s=false) (l : i<width k) :
    finish o true (compared o s k k i)=origin (execute o s) k i := by
  have a : Index.accept (compared o s k k i).test=label k (target o s) i :=
    accepted o s k i e h l
  rw [finish,if_pos rfl,execute,if_neg (show ¬jump o s=true by rw [h];decide),changed]
  cases o.useX <;> simp only [if_true,Bool.false_eq_true,if_false,a] <;> rfl

end Rule30.DoubleRelay.Bobbin.Weave.Counter
