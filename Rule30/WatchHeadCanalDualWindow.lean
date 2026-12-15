import Rule30.WatchHeadCanalDualGuard

/-! Locality and inversion for finite windows moving east
at speed one. The nine high cells at the early contact and
the prescribed 28 cells four ticks later determine the entire
37-cell window needed by the correction. -/
namespace Rule30.Cable.Dual.Guard
open Center.Reverse (word short invert invert_ok)
open Center (word_bit)
open Watched.Control.Motion.Vault.Ray (walk hop_bit)
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell

theorem splitWord (x : Row) (a : Int) (k v : Nat) :
    word x a (k+v)=word x a k+2^k*word x (a+↑k) v := by
  induction k generalizing a with
  | zero => simp [word]
  | succ k ih =>
    rw [Nat.succ_add,word,ih,word,Nat.pow_succ,show a+↑(k+1:Nat)=a+1+↑k by omega,
      Nat.mul_comm (2^k) 2,Nat.mul_assoc] <;> omega

theorem same {x y : Row} {a : Int} {w : Nat}
    (h : ∀i,a≤i → i<a+↑w → x i=y i) : word x a w=word y a w := by
  induction w generalizing a with
  | zero => rfl
  | succ w ih =>
    rw [word,word,h a (by omega) (by omega),ih (a:=a+1) (fun i u v => h i (by omega) (by omega))]

theorem crop (x : Row) (a : Int) {n w : Nat} (h : n≤w) : word x a w%2^n=word x a n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [splitWord,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (short ..)]

theorem reading (x : Row) (a : Int) (t : Nat) {k w : Nat} (h : k+2*t<w) :
    (walk (word x a w) t).testBit k=run x t (a+↑t+↑k) := by
  induction t generalizing k with
  | zero => rw [walk,word_bit _ _ (by omega),run,Int.natCast_zero,Int.add_zero]
  | succ t ih =>
    rw [walk,hop_bit,ih (by omega),ih (by omega),ih (by omega),run,step]
    congr 2 <;> omega

theorem move (x : Row) (a : Int) (t : Nat) {n w : Nat} (h : n+2*t≤w) :
    word (run x t) (a+↑t) n=walk (word x a w) t%2^n := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow]
  by_cases l : k<n
  · rw [word_bit _ _ l,decide_eq_true l,Bool.true_and,reading _ _ _ (by omega)]
  rw [decide_eq_false l,Bool.false_and]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem previous (x : Row) (a : Int) (t : Nat) (h : t≤4) :
    undo (word x a 9) t (word (run x t) (a-28+↑t) 28)=word x (a-28) 28 := by
  induction t with
  | zero => simp [undo,run]
  | succ t ih =>
    have e := invert_ok (run x t) (a-28+↑t) 28
    rw [show a-28+↑t+↑(28:Nat)=a+↑t by omega,move _ _ t (w:=9) (by omega)] at e
    rw [undo,run,show a-28+↑(t+1:Nat)=a-28+↑t+1 by omega,e,crop _ _ (by decide),ih (by omega)]

theorem switched (x : Row) (a : Int) (h : x a=true) :
    word (flipCell x a) (a-28) 37=word x (a-28) 28+2^28*(word x a 9-1) := by
  have u : word (flipCell x a) (a-28) 28=word x (a-28) 28 := by
    apply same
    intro i l r
    rw [flipCell,trial,if_neg (by omega)]
  have v : word (flipCell x a) (a+1) 8=word x (a+1) 8 := by
    apply same
    intro i l r
    rw [flipCell,trial,if_neg (by omega)]
  rw [splitWord _ _ 28 9,u,show a-28+↑(28:Nat)=a by omega,
    show word (flipCell x a) a 9=(flipCell x a a).toNat+2*word (flipCell x a) (a+1) 8 from rfl,
    show word x a 9=(x a).toNat+2*word x (a+1) 8 from rfl,v]
  rw [show flipCell x a a=false by rw [flipCell,trial,if_pos rfl,h];rfl,h]
  simp only [Bool.toNat_true,Bool.toNat_false]
  omega

end Rule30.Cable.Dual.Guard
