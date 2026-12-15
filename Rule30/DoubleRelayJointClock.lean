import Rule30.DoubleRelayJointBank

/-!
A dedicated odometer on the toggling controller. The fixed 512-tick
return of its upper twenty sites supplies the same taps for both
phases and all initial balances. At intermediate dates read the
corresponding delayed odometer without knowing the elapsed count.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine
open Ruler Packet

def stock : Row := fun j => if j<0 then false else (profile false).testBit j.toNat

theorem ready : Code stock false false false := by
  intro j hj
  by_cases u : j<0
  · rcases (show j= -2 ∨ j= -1 by omega) with rfl | rfl <;> rfl
  have g : word false false false=profile false <<< 2 := rfl
  rw [stock,if_neg u,g,Nat.testBit_shiftLeft,decide_eq_true (by omega),
    show (j+2).toNat-2=j.toNat by omega,Bool.true_and]

theorem pair (x : Row) : frame x 512=next (next x) := Ruler.add x 256 256

def clock : Rig where
  x := stock
  p := 512
  pos := by decide
  q := false
  active := by
    refine ⟨fun _ h => if_pos h,?_⟩
    intro i hi
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl
  fixed := by
    intro j hj
    have t : Code (next (next stock)) false true false := ready.step.step
    have g : word false true false=word false false false ^^^ (1 <<< 1) := rfl
    rw [pair,t j (by omega),ready j (by omega),g,Nat.testBit_xor,Nat.one_shiftLeft,
      Nat.testBit_two_pow,decide_eq_false (by omega),Bool.xor_false]

def instant (q : Bool) (y : Nat) := 512*y+256*q.toNat
def start (q : Bool) (y : Nat) := frame stock (instant q y)
def after (q : Bool) (y : Nat) := frame (start q y) 1

theorem reload (q : Bool) (y : Nat) : next (start q y)=start (!q) (y+q.toNat) := by
  rw [next,start,start,←Ruler.add]
  apply congrArg (frame stock)
  cases q <;> simp [instant] <;> omega

theorem digits (y : Nat) :
    bit (y+1)=(!bit y) ∧ bit ((y+1)/2)=(bit (y/2) ^^ bit y) := by
  by_cases u : y%2=1 <;> by_cases v : y/2%2=1 <;>
    simp [bit,u,v] <;> omega

theorem code (q : Bool) (y : Nat) : Code (start q y) q (bit y) (bit (y/2)) := by
  have e (n : Nat) : Code (start false n) false (bit n) (bit (n/2)) := by
    induction n with
    | zero =>
      rw [show start false 0=stock from Ruler.origin stock]
      exact ready
    | succ n ih =>
      have f := ih.step.step
      rw [reload,reload] at f
      simp only [Bool.toNat_false,Nat.add_zero,Bool.not_false,Bool.toNat_true,Bool.not_true,
        Bool.and_false,Bool.xor_false,Bool.and_true,Bool.xor_true] at f
      rw [(digits n).1,(digits n).2]
      exact f
  cases q
  · exact e _
  have g := (e y).step
  rw [reload] at g
  simpa only [Bool.not_false,Bool.toNat_false,Nat.add_zero,Bool.and_false,Bool.xor_false] using g

theorem tick (q : Bool) (y : Nat) : after q y 0=false ∧ after q y 1=(!q) ∧ after q y 3=(!q) := by
  have h := code q y
  change localRule (start q y 0) (start q y 1) (start q y 2)=false ∧
    localRule (start q y 1) (start q y 2) (start q y 3)=(!q) ∧
    localRule (start q y 3) (start q y 4) (start q y 5)=(!q)
  rw [h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide),
      h _ (by decide),h _ (by decide)]
  cases q <;> cases bit y <;> cases bit (y/2) <;> decide

def measure (t : Nat) (x : Row) (w : Nat) :=
  clock.clock.decode (clock.shift t) (read x) w

theorem delayed (t y w : Nat) :
    measure t (frame (clock.phase y) t) w=y%2^w := by
  apply clock.clock.read (clock.lawful t)
  intro i _
  rw [Odometer.Clock.sample,clock.state,Rig.shift,clock.full]

theorem decoded (q : Bool) (y w : Nat) :
    measure (256*q.toNat) (start q y) w=y%2^w := by
  rw [start,instant,Ruler.add]
  exact delayed (256*q.toNat) y w

theorem mid (q : Bool) (y w : Nat) :
    measure (256*q.toNat+1) (after q y) w=y%2^w := by
  rw [after,start,instant,←Ruler.add,Nat.add_assoc,Ruler.add]
  exact delayed (256*q.toNat+1) y w

theorem modulo (q : Bool) (y : Nat) : raw (start q y)=y%4 := by
  rw [raw,(code q y).bits.2.1,(code q y).bits.2.2,number]
  by_cases u : y%2=1 <;> by_cases v : y/2%2=1 <;> simp [bit,u,v] <;> omega

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine
