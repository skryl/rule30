import Rule30.TwiceSpacing

/-!
Two successive decrements on the same rays of a single unedited
orbit. For every finite register the complete input, first result
and second result occur at three common dates. The final two
borrows are read physically just past the register.
-/
namespace Rule30.Twice
open Diamond (Digits borrow number number_congr slot)
open Diagonal.Packets.Ground (right)

variable {i n : Nat}

theorem at_high (d : Digits) (m : Nat) (h : i≤n) :
    Bit (array d) (date n m) (ray (i+1)) (d (i+1))
      (borrow d true (i+1)) (borrow (dec d) true (i+1)) := by
  have e := sync (d 0) (spaced (rest d)) m h
  have z := high (d 0) (spaced (rest d)) (slot i)
  rw [found,encoded,← first_borrow,← second_borrow] at z
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact (e 196 _ (Int.le_refl _)).trans z.old
  · exact (e 203 _ (Int.le_refl _)).trans z.preFirst
  · exact (e 204 _ (Int.le_refl _)).trans z.first
  · exact (e 215 _ (Int.le_refl _)).trans z.preSecond
  · exact (e 216 _ (Int.le_refl _)).trans z.second
  · exact (e 203 (addr (slot i)+2) (by omega)).trans z.firstBorrow
  · exact (e 203 (addr (slot i)+10) (by omega)).trans z.secondBorrow

theorem simultaneous (d : Digits) (m : Nat) (h : i≤n+1) :
    Write (array d) (date n m) (ray i) (d i)
      (borrow d true i) (borrow (dec d) true i) := by
  cases i with
  | zero =>
    have e := sync (d 0) (spaced (rest d)) m (Nat.zero_le n)
    have z := low (d 0) (spaced (rest d))
    have ge : addr (slot 0)≤24 := by decide
    exact ⟨(e _ _ ge).trans z.old,(e _ _ ge).trans z.preFirst,
      (e _ _ ge).trans z.first,(e _ _ ge).trans z.preSecond,
      (e _ _ ge).trans z.second⟩
  | succ i => exact (at_high d m (Nat.le_of_succ_le_succ h)).toWrite

def sample (r : Row) (t : Nat) : Digits := fun i => right r t (ray i)

theorem rows (d : Digits) (n a b c : Nat) :
    let r := array d
    let j := ray (n+1)
    let x := number (sample r (date n a+196)) (n+1)
    let y := number (sample r (date n b+204)) (n+1)
    let z := number (sample r (date n c+216)) (n+1)
    x=number d (n+1) ∧
    y+1=x+2^(n+1)*(right r (date n b+203) (j+2)).toNat ∧
    z+1=y+2^(n+1)*(right r (date n c+203) (j+10)).toNat := by
  intro r j x y z
  have hx : x=number d (n+1) :=
    number_congr (fun _ h => (simultaneous d a (Nat.le_of_lt h)).old)
  have hy : y=number (dec d) (n+1) :=
    number_congr (fun _ h => (simultaneous d b (Nat.le_of_lt h)).first)
  have hz : z=number (dec (dec d)) (n+1) :=
    number_congr (fun _ h => (simultaneous d c (Nat.le_of_lt h)).second)
  have p : right r (date n b+203) (j+2)=borrow d true (n+1) :=
    (at_high d b (Nat.le_refl n)).firstBorrow
  have q : right r (date n c+203) (j+10)=borrow (dec d) true (n+1) :=
    (at_high d c (Nat.le_refl n)).secondBorrow
  rw [hx,hy,hz,p,q]
  exact ⟨rfl,Diamond.arithmetic d true (n+1),Diamond.arithmetic (dec d) true (n+1)⟩

end Rule30.Twice
