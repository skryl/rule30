import Rule30.WatchHeadCanalLatchPhase

/-! A fixed sixteen-bit western word tests the live window. Its
state after eight ticks is exactly one of 000000000 and 000000001
in increasing-site order. All sites outside the finite proof cone
are unrestricted. -/
namespace Rule30.Cable.Latch
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
open Center.Reverse (word short)
open Center (word_bit)
open Watched.Control.Motion.Vault.Ray (walk)
open Dual.Guard (move splitWord same)

def edit (x : Row) (i : Int) (e : Bool) := if e then flipCell x i else x
def patch (z : Nat) (e : Bool) := if e then z ^^^ 2^16 else z
def middle (x : Row) (m : Int) (e f : Bool) :=
  edit (run (edit x m e) 4) (m+4) f
def gate (x : Row) (m : Int) (e f : Bool) := run (middle x m e f) 4
def read (z : Nat) (e f : Bool) := walk (patch (walk (patch z e) 4%2^17) f) 4%2^9
def answer (a b e f : Bool) := b && !e && (a || !f)
def inlet (a b : Bool) := 0x6a08+2^16*profile a b

theorem west (x : Row) (i : Int) (e : Bool) : ∀j<i,edit x i e j=x j := by
  intro j h
  cases e
  · rfl
  rw [edit,if_pos rfl,flipCell,trial,if_neg (by omega)]

theorem changedWord (x : Row) (m : Int) (e : Bool) {w : Nat} (l : 16<w) :
    word (edit x (m+16) e) m w=patch (word x m w) e := by
  cases e
  · rfl
  rw [edit,if_pos rfl,patch,if_pos rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases g : i<w
  · rw [word_bit _ _ g,word_bit _ _ g,flipCell,trial]
    by_cases f : i=16
    · subst i
      simp
    rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]
  have r := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt g)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) r),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) r),decide_eq_false (by omega)]
  rfl

theorem equation (x : Row) (m : Int) (e f : Bool) :
    word (gate x m e f) (m-8) 9=read (word x (m-16) 25) e f := by
  have p := changedWord x (m-16) e (w:=25) (by decide)
  have q := changedWord (run (edit x m e) 4) (m-12) f (w:=17) (by decide)
  rw [show m-16+16=m by omega] at p
  rw [show m-12+16=m+4 by omega] at q
  have h := move (edit x m e) (m-16) 4 (n:=17) (w:=25) (by decide)
  have k := move (middle x m e f) (m-12) 4 (n:=9) (w:=17) (by decide)
  rw [show m-16+↑(4:Nat)=m-12 by omega,p] at h
  rw [show m-12+↑(4:Nat)=m-8 by omega,middle,q,h] at k
  exact k

theorem checked (a b e f : Bool) :
    read (inlet a b) e f=256*(answer a b e f).toNat := by
  cases a <;> cases b <;> cases e <;> cases f <;> decide +kernel

theorem opened {x : Row} {m : Int} {a b : Bool} (e f : Bool)
    (low : word x (m-16) 16=0x6a08) (high : word x m 9=profile a b) :
    word (gate x m e f) (m-8) 9=256*(answer a b e f).toNat := by
  rw [equation,splitWord _ _ 16 9,low,show m-16+↑(16:Nat)=m by omega,high]
  exact checked ..

theorem current {x : Row} {m : Int} {a b : Bool}
    (h : word x m 9=profile a b) : x m=b ∧ run x 4 (m+4)=(a || b) := by
  have u := word_bit x m (show 0<9 by decide)
  have v := Dual.Guard.reading x m 4 (k:=0) (w:=9) (by decide)
  rw [h,Int.natCast_zero,Int.add_zero] at u v
  rw [←u,←show (walk (profile a b) 4).testBit 0=run x 4 (m+4) from v]
  cases a <;> cases b <;> decide +kernel

end Rule30.Cable.Latch
