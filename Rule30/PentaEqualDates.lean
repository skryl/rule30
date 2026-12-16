import Rule30.PentaEqualMask

/-! No common opening date is assumed. Every generated head is a high
and each active input reaches it at a different physical time. -/
namespace Rule30.Penta.Equal
open Rotor.Front.Pair.Compass
open Queue.Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
open HiddenTile.Ivy.Fifo (Word line)
open Bridge (q stepSize)
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 180000
variable {x y : Bool}

def calendar (x y : Bool) : Nat → Nat
  | 0 => 18
  | 1 => if x then 275 else 19
  | _ => if x then (if y then 3355 else 283) else 411

def epoch (x y : Bool) (k : Nat) := 8*(calendar x y k+8^k)
def position (x y : Bool) (k : Nat) : Int := ↑(epoch x y k)-↑(dist k)

private theorem number (x y : Bool) (M : Veil.Key)
    (g : M 2=(!x && y)) (l : x=true → y=true → M 3=true) (i : Fin 3) (h : tape x y i.val≠[]) :
    Veil.face 2 i.val M (tape x y i.val)=calendar x y i.val := by
  rcases i with ⟨_|_|_|i,r⟩
  · exact Veil.begin_at M [x,y]
  · cases x
    · rfl
    change 3+8*(2+8*((if true=M 2 then 6 else 4)+8*0))=275
    rw [g];rfl
  · cases x <;> cases y
    · exact False.elim (h rfl)
    · change 3+8*(3+8*((if true=M 2 then 6 else 4)+8*0))=411
      rw [g];rfl
    · change 3+8*(3+8*((if true=M 2 then 6 else 4)+8*0))=283
      rw [g];rfl
    change 3+8*(3+8*((if true=M 2 then 6 else 4)+
      8*((if true=M 3 then 6 else 4)+8*0)))=3355
    rw [g,l rfl rfl];rfl
  omega

theorem date (x y : Bool) (i : Fin 3) (h : tape x y i.val≠[]) :
    Veil.opening program q (raw x y) 2 i.val=calendar x y i.val := by
  exact (Veil.certified program q [x,y] (loaded x y) i.val
    (Veil.earlier_live program _ _ h)).2.trans (number x y (key x y) (masks x y 2)
      (by rintro rfl rfl;exact last) i h)

theorem cursor (x y : Bool) (i : Fin 3) (h : tape x y i.val≠[]) :
    Veil.cursor (calendar x y i.val)=i.val := by
  rw [←date x y i h]
  exact (Veil.layout program q [x,y] (loaded x y) i.val
    (Veil.earlier_live program _ _ h)).1

theorem sample (x y : Bool) (i : Fin 3) (h : tape x y i.val≠[]) :
    run (raw x y) (epoch x y i.val) (position x y i.val)=(tape x y i.val).head?.getD false := by
  have g := Veil.read_phase program q [x,y] (loaded x y) i.val h
  have a := date x y i h
  unfold raw at a
  rw [show [x,y].length=2 from rfl,a,Veil.literal,Veil.readAt,cursor x y i h,stepSize,taps ⟨i.val,by omega⟩] at g
  rw [position,Int.sub_eq_add_neg,Int.add_comm]
  exact g

theorem high (h : (x || y)=true) :
    run (raw x y) (epoch x y 2) (position x y 2)=true := by
  have g := sample x y 2 (active h 2)
  change run _ _ _=(tape x y 2).head?.getD false at g
  rw [born h] at g
  exact g

theorem cost (x y : Bool) (j : Fin 2) :
    run (raw x y) (8*Veil.due 2 (2+j.val) 1)
      (-↑(dist (2+j.val))+↑(8*Veil.due 2 (2+j.val) 1))=key x y (2+j.val) := by
  have f := Veil.measured q 2 (phase x y) (2+j.val) 1 0 (by omega) (by decide)
  have u : q.tap (Veil.rank (2+j.val))= -↑(dist (2+j.val)) := taps ⟨_,by omega⟩
  rw [Veil.key_literal,Nat.add_zero,u,stepSize] at f
  exact f

end Rule30.Penta.Equal
