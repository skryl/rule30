import Rule30.PentaMatchSource

namespace Rule30.Penta.Match
open Rotor.Front.Pair.Compass
open Queue (Panel)
open Queue.Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 4000000

def calendar (b : Bool) : Nat → Nat
  | 0 => 18
  | 1 => if b then 19 else 2451
  | 2 => 2459
  | _ => 2523

private theorem number (b : Bool) (M : Veil.Key) (u : M 2=false) (v : M 3=(!b))
    (i : Fin 4) : Veil.face 2 i.val M (tape b i.val)=calendar b i.val := by
  rcases i with ⟨_|_|_|_|i,h⟩
  · rw [show tape b 0=input b from rfl]
    exact Veil.begin_at M (input b)
  · cases b
    · rw [show tape false 1=[false,false,false] from rfl]
      change 3+8*(2+8*((if false=M 2 then 6 else 4)+
        8*((if false=M 3 then 6 else 4)+8*0)))=2451
      rw [u,v];rfl
    rfl
  · rw [(born b).1]
    change 3+8*(3+8*((if false=M 2 then 6 else 4)+
      8*((if b=M 3 then 6 else 4)+8*0)))=2459
    rw [u,v];cases b <;> rfl
  · rw [(born b).2.1]
    change 3+8*(3+8*(7+8*((if b=M 3 then 6 else 4)+8*0)))=2523
    rw [v];cases b <;> rfl
  omega


theorem date (b : Bool) (i : Fin 4) : Veil.whenAt program q (input b) i.val=calendar b i.val := by
  have v := (Veil.follows program q (input b) i.val
    (Veil.earlier_live program _ _ (active b i))).2
  rw [fitted] at v
  exact v.trans (number b (key b) (masks b 2) (masks b 3) i)

theorem cursor (b : Bool) (i : Fin 4) : Veil.cursor (calendar b i.val)=i.val := by
  rw [←date]
  exact (Veil.dimensions program q (input b) i.val
    (Veil.earlier_live program _ _ (active b i))).1

def epoch (b : Bool) (k : Nat) := 32*(calendar b k+8^k)
def site (b : Bool) (k : Nat) : Int := ↑(epoch b k)-↑(dist k)

theorem sample (b : Bool) (i : Fin 4) :
    run (raw b) (epoch b i.val) (site b i.val)=(tape b i.val).head?.getD false := by
  have h := Veil.reads program q (input b) i.val (active b i)
  rw [date,Veil.literal,Veil.readAt,cursor,stepSize,taps i] at h
  rw [site,Int.sub_eq_add_neg,Int.add_comm]
  exact h

theorem same (b : Bool) : run (raw b) 97120 97081=b := by
  have z : run (raw b) (epoch b 3) (site b 3)=(tape b 3).head?.getD false := sample b 3
  have e : (tape b 3).head?.getD false=b := by rw [(born b).2.1];rfl
  have a : epoch b 3=97120 := by cases b <;> decide +kernel
  have d : site b 3=97081 := by cases b <;> decide +kernel
  rw [e,a,d] at z
  exact z

end Rule30.Penta.Match
