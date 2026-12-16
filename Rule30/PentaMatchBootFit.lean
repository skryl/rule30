import Rule30.PentaMatchBootMask

namespace Rule30.Penta.Match.Boot
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 4000000
theorem first : Veil.Boot.flag q 0 0=false := by
  rw [Veil.Boot.flag,Veil.Boot.probe,q.clock]
  exact q.starts 0

theorem place : q.tap (Veil.Boot.ray 1)= -24 := by
  have f : Queue.Fast.Film.Checks (0x36000000000 >>> 15) 42 16
      (32*2^3) ((0x36000000000 >>> 15) ^^^ 1) := by decide +kernel
  exact whereAt 3 15 (Queue.Fast.Film.verify f)

private theorem earlier (s z : Nat)
    (h : Queue.Fast.Film.Checks (0x36000000000 >>> 15) 42 16 (32*(s+16)) z)
    (l : z.testBit 0=false) : Veil.Boot.flag q s 1=false := by
  have e := (reference 15).run (32*(s+16)) 0
  rw [Int.natCast_zero,Int.add_zero,Queue.Fast.Film.verify h,l] at e
  rw [Veil.Boot.flag,Veil.Boot.probe,q.clock,place,←Nat.zero_add (s+_),←q.offset,stepSize]
  exact e

private theorem once (b : Bool) : Veil.Boot.load q (input b) 1=if b then 0 else 2 := by
  have x : Veil.mask q 2 0 0=false :=
    (Veil.kept q 2 0 0 1 (by decide)).symm.trans (Match.masks true 0)
  have len : (input b).length=2 := rfl
  have a : (input b).getD 0 false=(!b) := rfl
  have g : Veil.Boot.mark q (input b) 0 0=0 := by
    rw [Veil.Boot.mark,first]
    rfl
  rw [Veil.Boot.load,Veil.Boot.load,g]
  change (if Veil.mask q (input b).length 0 0=(input b).getD 0 false then _ else _)=_
  rw [len,a,x]
  cases b <;> rfl

private theorem second (b : Bool) :
    Veil.Boot.mark q (input b) (Veil.Boot.load q (input b) 1) 1=if b then 8 else 10 := by
  have l : Veil.Boot.flag q 2 1=false := earlier 2 0x6c00312 (by decide +kernel) rfl
  have r : Veil.Boot.flag q 0 1=false := earlier 0 0x6c00000 (by decide +kernel) rfl
  rw [once,Veil.Boot.mark]
  cases b
  · simp only [Bool.false_eq_true,if_false,l]
    rfl
  · simp only [if_true,r]
    rfl

theorem fitted (b : Bool) : Veil.Boot.seed q (input b)=phase b := by
  have g : Veil.mask q 2 10 1=false := masks false 1
  have h : Veil.mask q 2 8 1=false := by
    have z : (!Veil.mask q 2 8 1)=true := (Veil.turn q 2 8 1).symm.trans (masks true 1)
    simpa only [Bool.not_eq_true'] using z
  have len : (input b).length=2 := rfl
  have c : (input b).getD 1 false=b := rfl
  rw [Veil.Boot.seed,len,Veil.Boot.load,second]
  simp only [len,c]
  cases b
  · simp only [Bool.false_eq_true,if_false,g]
    rfl
  · simp only [if_true,h]
    rfl

end Rule30.Penta.Match.Boot
