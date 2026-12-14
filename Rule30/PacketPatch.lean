import Rule30.PacketRelay

/-!
Changing the low relay bit can also affect subsequent digits on
the same diagonal. The next 12 sites of the preceding scan encode
a fixed drive word, so all four new input pairs remain legal.
-/
namespace Rule30.Diagonal.Packets
open Sections
open GrowingWord (append write last scan one put)

variable {u v t : Tape} {n : Nat} {d : Digit}

def supply (t : Tape) := append drive (dec (classify one) t)

theorem drive_output (d : Digit) (t : Tape) :
    enc (classify d) (supply t) = append (write d drive) t := by
  change scan d (append drive _) = _
  rw [GrowingWord.split,drive_end,GrowingWord.scan,right]

theorem supply_iff :
    drop u n = append (relay d) t ↔
    u n = d ∧ drop (undo u) (n+1) = supply t := by
  have cut := Sections.cut (undo u) n
  rw [(inverse _).2] at cut
  constructor
  · intro h
    have a : u n = d := congrFun h 0
    refine ⟨a,?_⟩
    have e : drop u (n+1) = append (write d drive) t := by
      funext i
      have f := congrFun h (1+i)
      rw [drop,← Nat.add_assoc] at f
      rw [Nat.add_comm 1 i] at f
      exact f
    rw [cut,a,← drive_output] at e
    exact (left _ _).symm.trans ((congrArg (dec (classify d)) e).trans (left _ _))
  rintro ⟨a,b⟩
  rw [a,b,drive_output] at cut
  funext i
  cases i with
  | zero => exact a
  | succ i =>
    rw [drop,show n+(i+1)=n+1+i by omega]
    exact congrFun cut i

def outPair (y b : Bool) : Digit := (y && !b, b ^^ !y)

theorem deliver (y b : Bool) (t : Tape) :
    updateTail y (append (relay (!b,b)) t) = append (relay (outPair y b)) t := by
  cases y with
  | true =>
    have h : outPair true b = (!b,b) := by cases b <;> rfl
    rw [h];rfl
  | false =>
    let u := append (relay (!b,b)) t
    have e : drop (undo u) (0+1) = supply t := (supply_iff.mp
      (show drop u 0 = append (relay (!b,b)) t from
        funext (fun i => by rw [drop,Nat.zero_add]))).2
    have a : drop (lower u) 0 = append (relay (outPair false b)) t := by
      apply supply_iff.mpr
      constructor
      · cases b <;> rfl
      · have q : drop (undo (lower u)) 1 = drop (undo u) 1 := by
          funext i
          rw [drop,drop,Nat.add_comm 1,undo]
          exact congrFun (left .complement (undo u)) (i+1)
        exact q.trans e
    rw [show drop (lower u) 0 = lower u from funext (fun i => by rw [drop,Nat.zero_add])] at a
    exact a

theorem Linked.patch {r : Row} {s : Nat} (b : Blank r)
    (h : Linked (pairAt r (s+1)) n d t) (z : Digit) :
    Linked (Sweep.branch r (s+1) n z (s+1)) n z t := by
  have old := supply_iff.mp h.tail
  constructor
  · apply h.active.prefix
    intro i hi
    rw [Sweep.changed b, Sweep.splice_before _ _ _ _ hi, ← b.advance]
  rw [supply_iff,Sweep.written]
  refine ⟨rfl,?_⟩
  rw [← old.2,Sweep.changed b,b.advance,(inverse _).1]
  funext i
  rw [drop,drop,Sweep.splice_input,if_neg (by omega)]

end Rule30.Diagonal.Packets
