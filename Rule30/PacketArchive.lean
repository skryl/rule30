import Rule30.PacketWords

/-!
The consumed prefix retains the old register and both alternatives
of each command, including the unselected alternative. A finite
decoder retrieves the records in reverse order.
-/
namespace Rule30.Diagonal.Packets
open GrowingWord (append unwind unwind_write)
open Forward (Op act options)

def unpass (p : List Digit) : Nat → List Digit
  | 0 => p
  | k+1 => unpass (unwind zero p) k

theorem undo_passes (p : List Digit) (k : Nat) : unpass (passes p k) k = p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [passes,unpass,unwind_write,ih]

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def pick (p : List Digit) (i : Nat) := p[i]?.getD zero

theorem pick_block (x : Bool) (c : Op) {i : Nat} (hi : i<228) :
    pick (block x c) i = if i=0 then (true,x) else letter c i := by
  rw [pick,List.getElem?_eq_getElem (by rw [block_size];exact hi),Option.getD_some]
  simp only [block,List.getElem_ofFn]

def decodeBlock (r : List Digit) : Bool × Op :=
  ((pick r 0).2,options (pick r 125).2 (pick r 70).1)

theorem decode (x : Bool) (c : Op) : decodeBlock (block x c) = (x,c) := by
  have e : options (act c false) (act c true) = c := by decide +revert +kernel
  rw [decodeBlock,pick_block _ _ (by decide),pick_block _ _ (by decide),
      pick_block _ _ (by decide),if_pos rfl,if_neg (by decide),if_neg (by decide),
      (commands c).2.1,(commands c).2.2,e]

def pop (p : List Digit) : List Digit × Bool × Op :=
  let q := unpass p 84
  let k := q.length-228
  (q.take k,decodeBlock (q.drop k))

theorem retrieve (p : List Digit) (x : Bool) (c : Op) :
    pop (rewrite p x c) = (p,x,c) := by
  simp only [pop,rewrite,undo_passes,List.length_append,block_size,Nat.add_sub_cancel,
    List.take_left,List.drop_left,decode]

def archive (p : List Digit) (x : Bool) (w : Stream) : Nat → List Digit
  | 0 => p
  | k+1 => rewrite (archive p x w k) (track w x k) (w k)

def backtrack {α : Type} (f : α → α) (p : α) : Nat → α
  | 0 => p
  | k+1 => backtrack f (f p) k

theorem previous {α : Type} (f : α → α) (v : Nat → α)
    (h : ∀ i, f (v (i+1)) = v i) (j k : Nat) :
    backtrack f (v (j+k)) k = v j := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc,backtrack,h];exact ih

def rewind := backtrack (fun p => (pop p).1)

theorem rewind_archive (p : List Digit) (x : Bool) (w : Stream) (j k : Nat) :
    rewind (archive p x w (j+k)) k = archive p x w j := by
  apply previous _ (archive p x w) _ j k
  intro i
  dsimp only
  rw [archive,retrieve]

theorem record (p : List Digit) (x : Bool) (w : Stream) (j k : Nat) :
    (pop (rewind (archive p x w (j+1+k)) k)).2 = (track w x j,w j) := by
  rw [rewind_archive,archive,retrieve]

theorem archive_size (p : List Digit) (x : Bool) (w : Stream) (k : Nat) :
    (archive p x w k).length = p.length + 228*k := by
  induction k with
  | zero => simp [archive]
  | succ k ih => rw [archive,growth,ih,Nat.mul_succ,← Nat.add_assoc]

theorem family {p : List Digit} (a : Guarded p) (x : Bool) (w : Stream) (k : Nat) :
    Guarded (archive p x w k) ∧
    powers (append p (marked x w)) (84*k) =
      append (archive p x w k) (marked (track w x k) (shift w k)) := by
  induction k with
  | zero => exact ⟨a,rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ,Sweep.powers_add,ih.2,archive,track]
    have e := finite ih.1 (track w x k) (shift w k)
    rwa [show shift w k 0 = w k by simp [shift],
        show shift (shift w k) 1 = shift w (k+1) by
          funext i;unfold shift;rw [show i+1+k=i+(k+1) by omega]] at e

end Rule30.Diagonal.Packets
