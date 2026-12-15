import Rule30.WatchHeadCanalDualWindow

/-! A single early change may disturb the entire overlap.
At tick fourteen the eight unwanted differences have disappeared.
At the ninth site the discrepancy always survives. -/
namespace Rule30.Cable.Dual.Guard
open Center.Reverse (word short head)
open Center (word_bit)
open Watched.Control.Motion.Vault.Ray (walk)
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal (Sluice.ordinary)

variable {x : Row} {a : Int} {b : Bool}

theorem corrected (h : x a=true) (k : run x 4 (a+4)=true)
    (p : word (run x 4) (a-24) 29=plate b)
    (s : select (word x a 9)=b) :
    word (run (flipCell x a) 14) (a-14) 9=word (run x 14) (a-14) 9 ^^^ 256 := by
  have g : walk (word x a 9) 4%2=1 := by
    have z := move x a 4 (n:=1) (w:=9) (by decide)
    rw [←show 2^1=(2:Nat) from rfl,←z]
    have l := head (run x 4) (a+4) 0
    rw [k] at l
    have q := short (run x 4) (a+4) 1
    exact (Nat.mod_eq_of_lt q).symm.trans l
  have f : passed b (word x a 9)=true := by
    rw [←s]
    exact tested ⟨word x a 9,short x a 9⟩ ((head x a 8).trans (by rw [h];rfl)) g
  have q : preimage b (word x a 9)=word x (a-28) 28 := by
    rw [preimage,←p,crop _ _ (by decide)]
    rw [show a-24=a-28+↑(4:Nat) by omega,previous x a 4 (by decide)]
  rw [passed,beq_iff_eq,q] at f
  have u := move (flipCell x a) (a-28) 14 (n:=9) (w:=37) (by decide)
  have v := move (run x 4) (a-24) 10 (n:=9) (w:=29) (by decide)
  rw [show a-28+↑(14:Nat)=a-14 by omega,switched _ _ h] at u
  rw [show a-24+↑(10:Nat)=a-14 by omega,←run_add,p] at v
  rw [u,show 14=4+10 from rfl,v]
  exact f

theorem veto (h : x a=true) (k : run x 4 (a+4)=true)
    (p : word (run x 4) (a-24) 29=plate b)
    (s : select (word x a 9)=b) :
    (∀i<a-6,run (flipCell x a) 14 i=run x 14 i) ∧
    run (flipCell x a) 14 (a-6)=(!run x 14 (a-6)) := by
  have q (j : Nat) (l : j<9) :
      run (flipCell x a) 14 (a-14+↑j)=(run x 14 (a-14+↑j) ^^ (256:Nat).testBit j) := by
    rw [←word_bit (n:=9) (run (flipCell x a) 14) (a-14) l,corrected h k p s,Nat.testBit_xor,word_bit _ _ l]
  constructor
  · intro i hi
    by_cases l : i<a-14
    · exact (Sluice.ordinary (flipCell x a) a 14).west
        (x:=x) (by intro m e;rw [run,flipCell,trial,if_neg (by omega)]) 14 (by decide) i l
    obtain ⟨j,rfl⟩ : ∃j : Nat,i=a-14+↑j := ⟨(i-(a-14)).toNat,by omega⟩
    rw [q _ (by omega),show (256:Nat).testBit j=false by
      rw [show 256=2^8 by decide,Nat.testBit_two_pow,decide_eq_false (by omega)],Bool.xor_false]
  have r := q 8 (by decide)
  rw [show a-14+↑(8:Nat)=a-6 by omega,show (256:Nat).testBit 8=true by decide,
    Bool.xor_true] at r
  exact r

end Rule30.Cable.Dual.Guard
