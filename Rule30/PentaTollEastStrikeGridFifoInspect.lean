import Rule30.PentaTollEastStrikeGridFifoLedger

/-! Exact source recovery on the fixed-background family. A static
function distinguishes a final instruction from an original input slot
by looking at 69,564 western bits. This auxiliary computation never
changes the installed row. The live head and the alarm have their own
constant-size physical tests. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Inspect
open Two.Feedback.Five (Held)
open Routing.Op (LeftEq)
open Uniform (job atSlot)
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 680

def mark (x : Row) := run (Spool.plant 0 x) 69556 (-8)
def slot (x : Row) (k j : Nat) : Row :=
  if j≤k then Ledger.old x (524288*k) (524288*j) else run x (524288*(j-k))

def length (x : Row) (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let l := length x k n
    if mark (slot x k l) then l else l+1

def original (x : Row) (k n : Nat) :=
  List.ofFn fun j : Fin (length x k n) => slot x k j.val 7

def symbol (x : Row) (k i : Nat) := (Cyclic.tape (original x k (k+i+1)) k)[i]?
def generated (x : Row) (k : Nat) := Cyclic.tape (original x k k) k

variable {x y : Row} {k j i : Nat} {w : List Bool}

theorem localMark (e : ∀j,-69564≤j → j<0 → x j=y j) : mark x=mark y := by
  apply light_cone
  intro j l _
  by_cases g : j<0
  · rw [Spool.plant,Spool.plant,if_pos g,if_pos g,e j (by omega) g]
  rw [Spool.plant,Spool.plant,if_neg g,if_neg g]

theorem probe (h : LeftEq x y) : Held (Spool.plant 0 x) y 0 := by
  constructor
  · intro i l
    rw [Spool.plant,if_pos l,h _ l]
  intro i l
  simp only [Spool.plant,Int.zero_add,if_neg (by omega : ¬(i:Int)<0),
    if_pos (by omega : (i:Int)<8),Int.toNat_ofNat]

theorem fingerprint {c : Cyclic.Command} (h : LeftEq x (Cyclic.load c y)) :
    mark x=c.isNone := by
  have a := probe h
  rcases c with _|⟨(_|_),b⟩
  · exact (Stem.terminal 2 (y:=y) a).contact
  · exact (Cyclic.ignored b false true (y:=y) a).1.contact
  exact (Append.preliminary b false true (y:=y) a).1.contact

theorem index (l : j≤w.length) :
    mark (atSlot w j)=decide (w.length≤j) := by
  have b := (Uniform.bound w).1
  have h := ((Uniform.valid w).runs (show j≤(job w).size by omega)).base
  rw [Spool.Job.stock,show (job w).size-j=(job w).size-(j+1)+1 by omega,Spool.roll] at h
  rw [Uniform.same,fingerprint (c:=Cyclic.plan w j) h]
  rw [Cyclic.plan]
  by_cases d : j<w.length <;> simp [d,show (w.length≤j) ↔ ¬j<w.length by omega]

theorem edge (w : List Bool) : Ledger.Edge (Uniform.encoding.row w) := Uniform.east w

theorem position (w : List Bool) (k j : Nat) (i : Int) (l : i≤8) :
    slot (atSlot w k) k j i=atSlot w j i := by
  rw [slot,Uniform.atSlot,Uniform.atSlot]
  by_cases b : j≤k
  · rw [if_pos b]
    exact Ledger.earlier (edge w) (by omega) _ (by omega)
  rw [if_neg b,←run_add,show 524288*k+524288*(j-k)=524288*j by omega]

theorem limit (w : List Bool) (k n : Nat) :
    length (atSlot w k) k n=min n w.length := by
  induction n with
  | zero => simp [length]
  | succ n ih =>
    rw [length,ih]
    have d : mark (slot (atSlot w k) k (min n w.length))=decide (w.length≤min n w.length) :=
      (localMark (fun i _ h => position w k (min n w.length) i (by omega))).trans (index (by omega))
    rw [d]
    split <;> simp only [decide_eq_true_eq] at * <;> omega

theorem found (w : List Bool) (k n : Nat) :
    original (atSlot w k) k n=w.take n := by
  apply List.ext_getElem
  · rw [original,List.length_ofFn,limit,List.length_take]
  intro i b h
  rw [List.length_take] at h
  have d : i<w.length := by omega
  have l : i<(job w).size := Nat.lt_trans d (Uniform.bound w).1
  unfold original at b ⊢
  rw [List.getElem_ofFn,position _ _ _ _ (by decide),(Uniform.registers l).2.1,
    Cyclic.before d,List.headD_cons,List.getElem_take]

theorem read (w : List Bool) (k i : Nat) :
    symbol (atSlot w k) k i=(Cyclic.tape w k)[i]? := by
  rw [symbol,found]
  by_cases e : w.length≤k+i+1
  · rw [List.take_of_length_le e]
  rw [Cyclic.tape,Cyclic.tape,List.getElem?_append_left (by simp;omega),
    List.getElem?_append_left (by simp;omega),List.getElem?_drop,List.getElem?_drop,
    List.getElem?_take_of_lt (by omega)]

theorem after (e : w.length≤k) :
    generated (atSlot w k) k=Cyclic.tape w k := by
  rw [generated,found,List.take_of_length_le e]

theorem time {v : List Bool} (e : atSlot w k=atSlot v j) : k=j := by
  have h := Ledger.age (edge w) (edge v) (t:=524288*k) (s:=524288*j) e
  omega

theorem unique {v : List Bool} (e : atSlot w k=atSlot v j) : w=v ∧ k=j := by
  have a := time e
  subst j
  have b := found w k (max w.length v.length)
  rw [e,found,List.take_of_length_le (Nat.le_max_right ..),List.take_of_length_le (Nat.le_max_left ..)] at b
  exact ⟨b.symm,rfl⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Inspect
