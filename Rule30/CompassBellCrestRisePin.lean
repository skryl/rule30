import Rule30.CompassBellCrestRiseFrame

/-!
One diagnostic change, after the last gate but before its test.
The register may no longer be locked. Two lows still enter the
clearing operation, so setting site 2 low blocks all later reports.
Setting it high forces a report one ordinary tick later.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Dial
open Pulse (Word)
open Watched (alarm Locked)
open Watched.Control (input probe launch jump First)
open Watched.Control.Store (packet)
open Aperture.Digits.Xor (gate program)

def set (x : Row) (b : Bool) : Row := fun j => if j=2 then b else x j
def put (w : Nat) (b : Bool) := 2*(w/2)+b.toNat

theorem atZero (w : Nat) (b : Bool) : (put w b).testBit 0=b := by
  rw [put,Nat.testBit_zero]
  cases b <;> simp <;> omega

theorem changed (cs : List Nat) (w : Nat) (b : Bool) :
    set (input cs w) b=input cs (put w b) := by
  funext j
  by_cases h : j<2
  · rw [set,if_neg (by omega)]
    by_cases a : j=1
    · subst j
      simp only [input,launch,Watched.Control.edge,Nat.testBit_shiftLeft]
      rfl
    obtain ⟨i,rfl⟩ : ∃ i : Nat,j= -↑i := ⟨(-j).toNat,by omega⟩
    rw [input,input,launch,launch,Watched.Control.left,Watched.Control.left]
  obtain ⟨i,rfl⟩ : ∃ i : Nat,j=2+↑i := ⟨(j-2).toNat,by omega⟩
  rw [set,Watched.Control.operand,Watched.Control.operand]
  cases i with
  | zero => rw [atZero,if_pos (by decide)]
  | succ i =>
    rw [if_neg (by omega),Nat.testBit_succ,Nat.testBit_succ,
      show put w b/2=w/2 by unfold put;cases b <;> simp <;> omega]

def finalTest (w : Nat) := input (packet .test++probe) w

theorem reject {w : Nat} (h : w.testBit 0=false) : ¬alarm.eventually (finalTest w) := by
  let x := Watched.tick false (w <<< 1)
  have b : x.testBit 0=false := by
    rw [show x=Watched.tick false (w <<< 1) from rfl,Watched.tick_zero]
    simp [Nat.testBit_shiftLeft,h,localRule]
  have p := jump (0::94::3::probe) (w <<< 1) (by simp [Nat.testBit_shiftLeft])
  have q := jump (94::3::probe) x b
  obtain ⟨k,g⟩ := Watched.Control.Store.clear_word probe (Watched.tick false x) 40
  exact mt ((p.trans q).trans g).eventual.mp (Watched.Control.skip k.value)

theorem accept {w : Nat} (h : w.testBit 0=true) : First (finalTest w) 1 := by
  apply (jump (0::94::3::probe) (w <<< 1) (by simp [Nat.testBit_shiftLeft])).report
  rw [Watched.Control.gate]
  change (Watched.tick false (w <<< 1)).testBit 0=true
  rw [Watched.tick_zero]
  simp [Nat.testBit_shiftLeft,h,localRule]

variable {u : Stream} {w d : Nat}

theorem terminal (h : Locked w) (l : Live u d) (m : u.length=d+1) :
    ∃ z,run (finite u w) (400*d+300)=finalTest z := by
  induction u generalizing w d with
  | nil => contradiction
  | cons z u ih =>
    cases d with
    | zero =>
      have v : u=[] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at m;omega)
      subst u
      obtain ⟨y,_,g⟩ := Aperture.Digits.Xor.evaluated (bundle z) probe h (Nat.le_refl 4)
      rw [Nat.mul_zero,Nat.zero_add]
      have e := g.eq
      rw [show 100*((bundle z).pad-1)=300 from rfl] at e
      exact ⟨y,e⟩
    | succ d =>
      have a := (peel z u d).mp l
      obtain ⟨y,b,g⟩ := Aperture.Digits.Xor.pass (bundle z) (plan u) h (Nat.le_refl 4) a.1
      have e : run (finite (z::u) w) 400=finite u y := g.eq
      rw [show 400*(d+1)+300=400+(400*d+300) by omega,run_add,e]
      exact ih b.lock a.2 (by simpa using m)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Dial
