import Rule30.MovingLinkCrest

/-! Advance and retreat of an excluded word in a strip. A retreat
uses candidate preimages for every choice of two eastern bits, checking
their forward images and invoking left permutivity. -/
namespace Rule30.MovingLink.Angle
open Rotor.Front.Pair.Compass.Queue.Flare.Coast (extension trimmed inject)
open Center (word_bit)
open Center.Reverse (word short)
open Watched.Control.Motion.Vault.Ray (hop hop_bit)

private theorem suffix (x : Row) (d : Int) (w n : Nat) :
    word x d (n+w) >>> n=word x (d+n) w := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_shiftRight]
  by_cases h : j<w
  · rw [word_bit _ _ (by omega),word_bit _ _ h]
    congr 1
    omega
  have q := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short x (d+n) w)
    (Nat.pow_le_pow_right (by decide) (show w≤j by omega)))
  rw [q]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem glue (x : Row) (d : Int) (n w : Nat) :
    word x d (n+w)=word x d n + 2^n * word x (d+n) w := by
  rw [←suffix, Nat.shiftRight_eq_div_pow,
    ← trimmed x d (show n≤n+w by omega), Nat.mod_add_div]

private theorem advance (x : Row) (t : Nat) (d : Int) (w : Nat) :
    word (run x (t+1)) d w=hop (word (run x t) (d-1) (w+2))%2^w := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases l : j<w
  · rw [decide_eq_true l,Bool.true_and,word_bit _ _ l,run,step,hop_bit,
      word_bit _ _ (by omega),word_bit _ _ (by omega),word_bit _ _ (by omega)]
    congr 2 <;> omega
  rw [decide_eq_false l,Bool.false_and]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))

variable {p i w u v z : Nat}

theorem split (f : ∀ b : Fin 2, Bad p i (w+1) u v (z+2^w*b.val)) :
    Bad p i w u v z := by
  intro x d S A B t a l r g h
  obtain ⟨b,k⟩ := extension (run x t) (pos d S t+1) w 1
  rw [h] at k
  exact f b x d S A B t a l r g k

def forward (p i w z b : Nat) :=
  hop (low p i + 4*(z+2^w*b)) % 2^(w+2)

theorem next (r : 0<v) (f : ∀ b : Fin 4,
    (forward p i w z b.val)%2^(length i)=high p i →
    Bad p (later i) (w+2-length i) (u+1) (v-1) (forward p i w z b.val >>> length i)) :
    Bad p i w u v z := by
  intro x d S A B t a l y g h
  obtain ⟨b,k⟩ := extension (run x t) (pos d S t+1) w 2
  rw [h] at k
  obtain ⟨m,n⟩ := a t (by omega) (by omega)
  rw [g] at m n
  have e : forward p i w z b.val=word (run x (t+1)) (pos d S t) (w+2) := by
    rw [advance,show w+2+2=2+(w+2) by omega,glue _ _ 2 (w+2),m,
      show pos d S t-1+↑(2:Nat)=pos d S t+1 by omega,k]
    rfl
  have q : length i≤2 := by unfold length;have := progress i;omega
  have j : forward p i w z b.val%2^(length i)=high p i := by
    rw [e,trimmed _ _ (by omega),n]
  apply f b j x d S A B (t+1) a (by omega) (by omega) (by rw [slot_next,g])
  rw [e,show w+2=length i+(w+2-length i) by omega,suffix,
    pos_next,g]
  unfold length
  congr 1 <;> omega

def expected (p i z : Nat) :=
  high p i + 2^(length i)*z

theorem prev (l : 0<u) (y : Fin 4 → Nat)
    (f : ∀ b : Fin 4,
      y b >>> (length (earlier i)+w)=b.val ∧
      hop (y b)%2^(length (earlier i)+w)=expected p (earlier i) z ∧
      (y b%4=low p (earlier i) →
        Bad p (earlier i) (length (earlier i)+w) (u-1) (v+1) (y b/4))) :
    Bad p i w u v z := by
  intro x d S A B t a h r g e
  cases t with
  | zero => omega
  | succ t =>
    have j : slot S t=earlier i := by rw [slot_prev,g]
    obtain ⟨m,n⟩ := a t (by omega) (by omega)
    rw [j] at m n
    let k := length (earlier i)+w
    have q : word (run x (t+1)) (pos d S t) k = expected p (earlier i) z := by
      unfold k expected
      rw [glue,n,show pos d S t+↑(length (earlier i))=pos d S (t+1)+1 by
        rw [pos_next,j];unfold length;omega,e]
    let b : Fin 4 := ⟨word (run x t) (pos d S t-1+↑k) 2,short ..⟩
    have pfx : word (run x t) (pos d S t-1) (k+2)=y b := by
      rw [advance] at q
      apply inject (w:=k)
      · rw [suffix,(f b).1]
      exact q.trans (f b).2.1.symm
    have front : y b%4=low p (earlier i) := by
      rw [←pfx,show 4=2^2 by decide,trimmed _ _ (by omega)]
      exact m
    apply (f b).2.2 front x d S A B t a (by omega) (by omega) j
    rw [←pfx,show k+2=2+k by omega,show 4=2^2 by decide,
      ←Nat.shiftRight_eq_div_pow,suffix]
    congr 1
    omega

end Rule30.MovingLink.Angle
