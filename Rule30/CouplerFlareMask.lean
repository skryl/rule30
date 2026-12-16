import Rule30.CouplerFlareCatch

/-! Diagnostics alter subsets of the four actual newly written
taps at tick 170. The input, the original miss and every earlier
row are held fixed. A mask bit of one means toggle that cell. -/
namespace Rule30.Coupler.FlareMark
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal.Refrain (program current marked mark agrees active)
open Queue.Flare
open Center.Reverse (word short)
open Center (word_bit)
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false

abbrev Fault := Fin 16

def mask (f : Fault) :=
  2^189*(f.val.testBit 0).toNat + 2^188*(f.val.testBit 1).toNat +
  2^186*(f.val.testBit 2).toNat + 2^183*(f.val.testBit 3).toNat

def change (a : Int) (f : Fault) (x : Row) : Row :=
  fun i => x i ^^ (mask f).testBit (i-a).toNat

def trial (n : Nat) (f : Fault) := change (site n) f (run (board n true) 170)
def restart (n : Nat) (f : Fault) := run (trial n f) 6

theorem support (f : Fault) (i : Nat) :
    (mask f).testBit i=
      if i=189 then f.val.testBit 0 else
      if i=188 then f.val.testBit 1 else
      if i=186 then f.val.testBit 2 else
      if i=183 then f.val.testBit 3 else false := by
  by_cases h : i<190
  · have g : ∀ f : Fault,∀ j : Fin 190,
        (mask f).testBit j.val=
        if j.val=189 then f.val.testBit 0 else
        if j.val=188 then f.val.testBit 1 else
        if j.val=186 then f.val.testBit 2 else
        if j.val=183 then f.val.testBit 3 else false := by decide +kernel
    exact g f ⟨i,h⟩
  have m : ∀ f : Fault,mask f<2^190 := by decide +kernel
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (m f)
    (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem same {x : Row} {a i : Int} (f : Fault)
    (h : i≠a+189) (j : i≠a+188) (k : i≠a+186) (l : i≠a+183) :
    change a f x i=x i := by
  rw [change,support,if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega),Bool.xor_false]

variable (n : Nat) (f : Fault)

theorem natural : trial n 0=run (board n true) 170 := by
  funext i
  rw [trial,change,show mask 0=0 by decide,Nat.zero_testBit,Bool.xor_false]

theorem one :
    trial n 1=Flare.Copy.flip (run (board n true) 170) (site n+189) := by
  funext i
  rw [trial,change,Flare.Copy.flip,show mask 1=2^189 by decide,Nat.testBit_two_pow]
  split
  · rw [decide_eq_true (by omega),Bool.xor_true]
  rw [decide_eq_false (by omega),Bool.xor_false]

theorem rejected (k : Nat) (w : Word) :
    ¬Binary.parse (sender n true) 4 (fun i => trial n 1 (i+170)) k (false::w)=true := by
  let c := sender n true
  have e : c.E+85=Binary.age 1 (false::[true,true,false]) := by rfl
  have v : c.tap (1+1)=site n+19 := (taps n).1
  apply Binary.noHead e
  rw [v,one]
  constructor
  · change Flare.Copy.flip _ _ (site n+19+170)≠run (board n true) 170 (site n+19+170)
    rw [Flare.Copy.flip,if_pos (by omega)]
    exact fun h => (Bool.not_eq_self _).mp h
  intro i l
  change Flare.Copy.flip _ _ (i+170)=run (board n true) 170 (i+170)
  rw [Flare.Copy.flip,if_neg (by omega)]

end Rule30.Coupler.FlareMark
