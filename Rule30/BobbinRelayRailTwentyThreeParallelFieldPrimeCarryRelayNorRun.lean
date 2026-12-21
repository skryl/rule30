import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayNor

/-!
Feed each NOR result back to the next operation. Every unread data bit
is preserved. The current control can be changed once for a separate
diagnostic run, after which the same recurrence applies.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s y a : Tape} {n i j k l m r t : Nat} {b d u : Bool}

namespace Nor

def stream (a : Tape) (i : Nat) : Tape :=
  fun j => tape (record (a (i+j/1092))) Switch.zero (j%1092)

theorem advance (a : Tape) (i : Nat) :
    stream a i=tape (record (a i)) (stream a (i+1)) := by
  funext j
  by_cases h : j<1092
  · rw [stream,Nat.div_eq_of_lt h,Nat.add_zero,Nat.mod_eq_of_lt h]
    exact Prime.early _ _ _ _ (by rw [size];exact h)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 1092≤j by omega)
  have d : drop (tape (record (a i)) (stream a (i+1))) 1092=stream a (i+1) := by
    simpa only [size] using Prime.tail (record (a i)) (stream a (i+1))
  exact Eq.trans (show stream a i (1092+r)=stream a (i+1) r by
    rw [stream,stream,show i+(1092+r)/1092=i+1+r/1092 by omega,
        show (1092+r)%1092=r%1092 by omega]) (congrFun d r).symm

theorem unchanged (a : Tape) (i k : Nat) :
    fillTrace (stack k) (stream a i)=stream a i := by
  funext j
  induction j using Nat.strongRecOn generalizing i with
  | ind j ih =>
    rw [advance a i,Weight.waiting]
    by_cases h : j<1092
    · exact Prime.early _ _ _ _ (by rw [size];exact h)
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 1092≤j by omega)
    change drop (tape (record (a i)) _) 1092 r=drop (tape (record (a i)) _) 1092 r
    rw [←size (a i),Prime.tail,Prime.tail]
    exact ih r (by omega) (i+1)

def payload (a : Tape) (i : Nat) := tape finish (stream a (i+1))

theorem supply (a : Tape) (i : Nat) :
    stream a i=tape latch (block (tape (gate (a i)) (payload a i))) := by
  rw [advance a i,record,tape_append,tape_append,tape_append]
  rfl

structure Ready (x : Tape) (n : Nat) (b : Bool) (a : Tape) (i : Nat) : Prop where
  live : Mark x n (prolonged (!b))
  data : drop x n=stream a i

abbrev Issued (x : Tape) (n : Nat) (b : Bool) (a : Tape) (i : Nat) :=
  Loaded x n (!b) a i (payload a i)

theorem Ready.bit (h : Ready x n b a i) : steps x 9 (n+10)=b :=
  Command.bit h.live (h.data.trans (supply a i))

theorem Ready.force (hn : 2≤n) (h : Ready x n b a i) (u : Bool) :
    Issued (steps (paused x n u) 327) (n+480) u a i := by
  obtain ⟨p,d⟩ := relay hn h.live (h.data.trans (supply a i)) u
  rw [block,payload,Weight.waiting,Weight.waiting,Weight.waiting,unchanged] at d
  obtain ⟨q,g⟩ := (SixPulse.full u).issue (by omega) p d
  rw [show 327=159+168 by rfl,steps_add,show n+480=n+240+240 by omega]
  refine ⟨g,?_⟩
  rw [Repeat.before,show trace _ _ _=stack 14 from q,
    (SixPulse.full u).after d,Weight.waiting,Weight.waiting,unchanged,payload]

theorem Ready.load (hn : 2≤n) (h : Ready x n b a i) :
    Issued (steps x 336) (n+480) b a i := by
  have f := Ready.force hn h b
  rw [same h.live (h.data.trans (supply a i)),←steps_add] at f
  exact f

theorem Issued.next (hn : 2≤n) (h : Issued x n b a i) :
    Ready (steps x 432) (n+612) (nextBit b (a i)) a (i+1) := by
  have d := h.data
  rw [payload] at d
  obtain ⟨f,e⟩ := (fold b (a i)).issue hn h.live d
  refine ⟨e,?_⟩
  rw [Repeat.before,show trace _ _ _=stack 36 from f,(fold b (a i)).after d,unchanged]

theorem Ready.next (hn : 2≤n) (h : Ready x n b a i) :
    Ready (steps x 768) (n+1092) (nextBit b (a i)) a (i+1) := by
  have q := Issued.next (by omega) (Ready.load hn h)
  rw [←steps_add] at q
  exact q

def acc (a : Tape) (i : Nat) (b : Bool) : Nat → Bool
  | 0 => b
  | j+1 => nextBit (acc a i b j) (a (i+j))

theorem Ready.repeat (hn : 2≤n) (h : Ready x n b a i) (j : Nat) :
    Ready (steps x (768*j)) (n+1092*j) (acc a i b j) a (i+j) := by
  induction j with
  | zero =>
    simpa only [Nat.mul_zero,Nat.add_zero,acc] using h
  | succ j ih =>
    rw [Nat.mul_succ,Nat.mul_succ,steps_add,←Nat.add_assoc,acc,←Nat.add_assoc]
    exact Ready.next (by omega) ih

theorem Issued.repeat (hn : 2≤n) (h : Issued x n b a i) (j : Nat) :
    Issued (steps x (768*j)) (n+1092*j) (acc a i b j) a (i+j) := by
  induction j with
  | zero =>
    simpa only [Nat.mul_zero,Nat.add_zero,acc] using h
  | succ j ih =>
    have f := Ready.load (by omega) (Issued.next (by omega) ih)
    rw [←steps_add] at f
    rw [Nat.mul_succ,Nat.mul_succ,steps_add,←Nat.add_assoc,acc,←Nat.add_assoc]
    exact f

theorem acc_add (a : Tape) (i : Nat) (b : Bool) (j k : Nat) :
    acc a i b (j+k)=acc a (i+j) (acc a i b j) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [←Nat.add_assoc,acc,acc,ih,←Nat.add_assoc]

theorem depends (a : Tape) (i : Nat) (b : Bool) (j : Nat) :
    acc a i (!b) j ≠ acc a i b j ↔ ∀k<j,a (i+k)=false := by
  induction j with
  | zero => cases b <;> simp [acc]
  | succ j ih =>
    have q : ∀b d c,nextBit b d ≠ nextBit c d ↔ b≠c ∧ d=false := by decide +kernel
    rw [acc,acc,q,ih]
    constructor
    · rintro ⟨p,g⟩ k l
      by_cases e : k=j
      · subst k
        exact g
      exact p _ (by omega)
    intro h
    exact ⟨fun k l => h k (by omega),h j (by omega)⟩

end Nor

end Field.Pair.Prime.SixPulse.Command

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
