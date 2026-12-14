import Rule30.TransitStreamCode

/-!
A fixed left background of period 123 feeds the data 11 at
every visit. A 22-bit subword synchronizes the inverse on all
256 states, so inserting a record costs at most one more period
of finite initial patch. No change of background phase is needed.
-/
namespace Rule30.Transit.Stream.Code

def cycle : Nat → Nat
  | 0 => 224
  | i+1 => feed (cycle i) ((cycle i).testBit 1)

def base : Tape := fun i => (cycle i).testBit 1

theorem repeats (i : Nat) : cycle (i+123)=cycle i := by
  induction i with
  | zero => decide +kernel
  | succ i ih => rw [Nat.succ_add,cycle,ih,cycle]

theorem periodic (i : Nat) : base (i+123)=base i := by rw [base,base,repeats]

theorem walk.base (i : Nat) : walk Code.base 224 i=cycle i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [walk,ih,cycle];rfl

theorem default : prepend (true,true) base=base := by
  funext i
  have e : start (true,true)=224 := rfl
  rw [prepend,window,e,walk.base,low _ _ (by decide),cycle,feed,
    Nat.testBit_shiftRight,low _ _ (by decide)]
  rfl

private def word : Tape := fun i => (0x31d7a2:Nat).testBit i

private theorem bits : ∀ i : Fin 22, base (97+i.val)=word i.val := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem reset : ∀ z : Fin 256, walk word z.val 22=15 := by
  decide +kernel

private theorem copy (w : Tape) (z : Nat) (k : Nat) (i : Nat) (le : i≤22)
    (h : ∀ j, j<22 → w (k+j)=word j) :
    walk w z (k+i) = walk word (walk w z k) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [← Nat.add_assoc,walk,walk,ih (by omega),h _ (by omega)]

theorem sync (w : Tape) (p : Nat) (tail : ∀ i, w (p+i)=base i)
    {z : Nat} (small : z<256) (j : Nat) :
    walk w z (p+(119+j))=cycle (119+j) := by
  induction j with
  | zero =>
    have e : p+(119+0)=p+97+22 := by omega
    rw [e,copy w z (p+97) 22 (by decide)
      (fun i lt => by rw [Nat.add_assoc,tail];exact bits ⟨i,lt⟩),
      reset ⟨_,walk.small w small _⟩]
    decide +kernel
  | succ j ih =>
    rw [← Nat.add_assoc 119 j,← Nat.add_assoc p,walk,ih,tail,cycle]
    rfl

theorem fixed (w : Tape) (p : Nat) (tail : ∀ i, w (p+i)=base i)
    (r : Pair) (i : Nat) : prepend r w (p+123+i)=base i := by
  rw [prepend,window,low _ _ (by decide),show p+123+i+1=p+(119+(i+5)) by omega,
    sync _ _ tail (start.small r),show 119+(i+5)=i+123+1 by omega,
    cycle,repeats,feed,Nat.testBit_shiftRight,low _ _ (by decide)]
  rfl

end Rule30.Transit.Stream.Code
