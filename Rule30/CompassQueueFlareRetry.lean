import Rule30.CompassQueueFlareSpanCode

/-! The same marked phase is tried on the first input symbol
and again on the generated one. The second literal input is
written at its actual tap, which depends on the first. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry
open Pulse (Word)
open CTS (Program next initial)
open Fast (Clock Top)
open Focus.Path (state elapsed)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

def program : Program where
  size := 2
  positive := by decide
  rules i := if i.val=0 then [] else [true]

def target : Plan.Target where
  prog := program
  mark := ⟨0,by decide⟩
  width := 2
  expands := by decide
  fits := by
    intro i
    change (if i.val=0 then ([]:Word) else [true]).length≤2
    split <;> decide

def input (a b : Bool) := [a,b]
def second (a : Bool) : Nat := if a then 24 else 21
def fuel (a b : Bool) := (0x1e5f68ec78 ^^^ (a.toNat*2^32)) ^^^ ((!b).toNat*2^(second a))
def board (n : Nat) (a b : Bool) := Rounds.install n (fuel a b)
def code (n : Nat) := Rounds.code n (fun w => fuel (w.head?.getD false) (w[1]?.getD false))

variable (n : Nat) (a b : Bool)

theorem placed : (code n).row (input a b)=board n a b := Rounds.encoded ..

theorem top : Top (board n a b) (site n) (fuel a b) := Rounds.initial n _

theorem ready : Armed (board n a b) (site n) :=
  Rounds.armed n (by cases a <;> cases b <;> decide)

theorem returns : ∀ i≥site n+↑(35:Nat),frame (board n a b) (2^1) i=board n a b i :=
  (top n a b).returns (k:=35) (by cases a <;> cases b <;> decide)

def clock := Rounds.clock n (fuel a b) 1 35 (launch 0 (input a b)) (returns n a b)

theorem loaded : (clock n a b).Loaded program := by
  have h : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (Ray.walk (fuel a b) 1).testBit (36+i.val))=Fast.raw program := by
    cases a <;> cases b <;> decide +kernel
  apply Eq.trans _ h
  unfold Clock.table
  congr 1
  funext i
  rw [←(top n a b).run 1 (36+i.val)]
  change frame (board n a b) 1 (site n+↑(35:Nat)+1+↑i.val)=_
  exact congrArg (frame (board n a b) 1)
    (show site n+↑(35:Nat)+1+↑i.val=site n+↑(36+i.val:Nat) by omega)

theorem firstTap : (clock n a b).tap 1=site n+32 :=
  (clock n a b).locate ((top n a b).higher 32) 1 (by
    rw [show (clock n a b).P=2 from rfl];cases a <;> cases b <;> decide)

theorem secondTap : (clock n a b).tap 4=site n+↑(second a) :=
  (clock n a b).locate ((top n a b).higher (second a)) 4 (by
    rw [show (clock n a b).P=2 from rfl];cases a <;> cases b <;> decide +kernel)

theorem childTap : (clock n false true).tap 7=site n+14 :=
  (clock n false true).locate ((top n false true).higher 14) 7 (by
    rw [show (clock n false true).P=2 from rfl];decide +kernel)

theorem literal :
    board n a b ((clock n a b).tap 1)=a ∧ board n a b ((clock n a b).tap 4)=b := by
  rw [firstTap,secondTap,top n a b (second a),show site n+32=site n+↑(32:Nat) from rfl,
    top n a b 32]
  cases a <;> cases b <;> decide

theorem toggle {y z j : Nat} (h : z=y ^^^ 2^j) :
    Copy.flip (Rounds.install n y) (site n+↑j)=Rounds.install n z := by
  funext i
  rw [Copy.flip,Rounds.install,Rounds.install,h,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases e : i=site n+↑j
  · rw [if_pos e,if_neg (by omega),if_neg (by omega),decide_eq_true (by omega),Bool.xor_true]
  rw [if_neg e]
  split
  · rfl
  rw [decide_eq_false (by omega),Bool.xor_false]

theorem retry :
    Copy.flip (board n true true) (site n+32)=board n false true :=
  toggle n (j:=32) (by decide)

theorem toggleSecond :
    Copy.flip (board n a false) (site n+↑(second a))=board n a true :=
  toggle n (by cases a <;> decide)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry
