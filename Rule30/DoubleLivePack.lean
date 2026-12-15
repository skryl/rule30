import Rule30.DoubleLiveTail

/-!
An executable inverse. Each packed integer holds a time column.
Given two adjacent columns, three bit operations produce the next
one to their left. Prepending its first bit assembles the row in
spatial order. The initial column is the raw pair of unary trains.
-/
namespace Rule30.Double.Live

private structure Stack where
  current : Nat
  next : Nat
  row : List Bool

private def raw (a : Train) (n : Nat) :=
  Watched.pack (List.ofFn fun i : Fin n => a i.val)

private theorem raw_bit (a : Train) (n t : Nat) (l : t<n) :
    (raw a n).testBit t=a t := by
  rw [raw,Watched.pack_bit,List.getElem?_eq_getElem (by rw [List.length_ofFn];exact l)]
  simp only [List.getElem_ofFn,Option.getD_some]

private def columns (a : Train) (n : Nat) : Nat → Stack
  | 0 =>
    let u := raw a n
    ⟨u,(u >>> 1) ^^^ u,[a 0]⟩
  | k+1 =>
    let s := columns a n k
    ⟨s.next,(s.next >>> 1) ^^^ (s.next ||| s.current),s.next.testBit 0 :: s.row⟩

private theorem correct (a : Train) (n k : Nat) :
    (∀ t, k+t<n → (columns a n k).current.testBit t=west a k t) ∧
    (∀ t, k+1+t<n → (columns a n k).next.testBit t=west a (k+1) t) := by
  induction k with
  | zero =>
    constructor
    · intro t l
      exact raw_bit a n t (by omega)
    intro t l
    change ((raw a n >>> 1) ^^^ raw a n).testBit t=_
    rw [Nat.testBit_xor,Nat.testBit_shiftRight,raw_bit _ _ _ (by omega),
      raw_bit _ _ _ (by omega),Nat.add_comm 1 t,west]
  | succ k ih =>
    refine ⟨ih.2,?_⟩
    intro t l
    let s := columns a n k
    change ((s.next >>> 1) ^^^ (s.next ||| s.current)).testBit t=_
    unfold s
    rw [Nat.testBit_xor,Nat.testBit_shiftRight,Nat.testBit_or,ih.2 _ (by omega),
      ih.2 _ (by omega),ih.1 _ (by omega),Nat.add_comm 1 t,west]

private theorem assembled (a : Train) (n k : Nat) (l : k<n) :
    (columns a n k).row=List.ofFn (fun i : Fin (k+1) => west a (k-i.val) 0) := by
  induction k with
  | zero => rw [List.ofFn_succ];rfl
  | succ k ih =>
    change (columns a n k).next.testBit 0 :: (columns a n k).row=_
    rw [List.ofFn_succ,ih (by omega),(correct a n k).2 0 (by omega)]
    simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ,Nat.succ_sub_succ_eq_sub]

/-- The cells from position −k up to and including zero. -/
def pack (a : Train) (k : Nat) := (columns a (k+1) k).row

theorem pack_eq (a : Train) (k : Nat) :
    pack a k=List.ofFn (fun i : Fin (k+1) => west a (k-i.val) 0) :=
  assembled a (k+1) k (by omega)

/- Unrolling the proof recursion in the interpreter uses one stack
frame per cell. Compute the very same patch with a tail-recursive loop
instead, using the library's stack-safe right fold for the first column. -/
private def advance (s : Stack) : Stack :=
  ⟨s.next,(s.next >>> 1) ^^^ (s.next ||| s.current),s.next.testBit 0 :: s.row⟩

private def loop : Nat → Stack → Stack
  | 0, s => s
  | k+1, s => loop k (advance s)

private theorem loop_columns (a : Train) (n k i : Nat) :
    loop k (columns a n i)=columns a n (i+k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    change loop k (columns a n (i+1))=_
    rw [ih,show i+1+k=i+(k+1) by omega]

private def bits (w : List Bool) :=
  w.foldr (fun b u => b.toNat ||| (u <<< 1)) (0 : Nat)

private theorem bits_pack (w : List Bool) : bits w=Watched.pack w := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [Watched.pack,← ih];rfl

def fastPack (a : Train) (k : Nat) : List Bool :=
  let u := bits (List.ofFn fun i : Fin (k+1) => a i.val)
  (loop k ⟨u,(u >>> 1) ^^^ u,[a 0]⟩).row

@[csimp] theorem pack_fast : pack=fastPack := by
  funext a k
  rw [fastPack,bits_pack]
  change (columns a (k+1) k).row=(loop k (columns a (k+1) 0)).row
  rw [loop_columns,Nat.zero_add]

end Rule30.Double.Live
