import Rule30.LampStopSail

/-!
Every useful ticket reappears on a single physical row, far to
the east of the moving trit. The waits between data and receiver
never have to fit in the part of the row being recalled.
-/
namespace Rule30.LampStop.Sail
open Packet TritLatch
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1800000

def front (m : Nat) := origin m+15
def atTime (l j : Nat) := ticks l j+2

theorem blank (n : Nat) (bs : Word) (i : Int) (h : front (width bs.length n)<i) :
    (code n).row bs i=false := by
  have e : (loader n bs).2.length=width bs.length n := full bs n
  rw [code,carries _ _ _ (by rw [e];unfold front origin at h;omega),raw,e]
  exact trit.initial_right _ _ _ (show (16:Int)≤_ by unfold front at h;omega)

theorem recall {x : Row} {z : Int} (f : ∀i,z<i → x i=false)
    (d k : Nat) (i : Int) (h : z-i<↑d) : run x (k*2^d) (i+↑(k*2^d:Nat))=x i := by
  have p (n : Nat) : Cascade.frame x z (n*2^d) (z-i)=x i := by
    induction n with
    | zero => simp [Cascade.frame,run,show z-(z-i)=i by omega]
    | succ j ih => rw [Nat.succ_mul,Cascade.prefix_period _ _ f _ _ _ h,ih]
  have g := p k
  rw [Cascade.frame,show z+↑(k*2^d:Nat)-(z-i)=i+↑(k*2^d:Nat) by omega] at g
  exact g

theorem returnAt (n j : Nat) (bs : Word) (i : Int)
    (h : front (width bs.length n)-i<↑(span bs.length)) :
    run ((code n).row bs) (ticks bs.length j) (i+↑(ticks bs.length j))=(code n).row bs i := by
  have u : ticks bs.length j=(216*2*(j+1))*2^span bs.length := by
    simp only [ticks,checkpoint,half,cycle,Nat.mul_assoc]
  rw [u]
  exact recall (blank n bs) _ _ _ h

def atSlot (m l k j : Nat) := Shuttle.anchor m k+↑(ticks l j)

theorem location (m l k : Nat) (h : k<slots l) :
    front m-Shuttle.anchor m k<↑(span l) := by
  unfold front Shuttle.anchor span;omega

theorem slot (n j : Nat) (bs : Word) (k : Nat) (b : Bool)
    (h : (Shuttle.stream bs)[k]?=some b) :
    Has (run ((code n).row bs) (ticks bs.length j)) (atSlot (width bs.length n) bs.length k j) 326
      (trit.command (Shuttle.command b)) := by
  have u := mounted n bs k b h
  rw [Nat.zero_add] at u
  have g := (List.getElem?_eq_some_iff.mp h).choose
  rw [Shuttle.length] at g
  have w := location (width bs.length n) bs.length k g
  intro i l
  rw [atSlot,show Shuttle.anchor (width bs.length n) k+↑(ticks bs.length j)+↑i=
    Shuttle.anchor (width bs.length n) k+↑i+↑(ticks bs.length j) by omega,
    returnAt n j bs _ (by omega)]
  exact u i l

theorem disjoint (m l j k : Nat) (h : k<slots l) :
    post l m j+16<atSlot (width l m) l k j := by
  have a := enough l j
  have v := location (width l m) l k h
  have x : span l<cycle l := Nat.lt_two_pow_self
  have t : cycle l≤half l j := by rw [half,Nat.succ_mul];omega
  unfold front at v
  unfold post atSlot ticks checkpoint
  unfold origin at *
  omega

theorem ordered (l j : Nat) : atTime l j<atTime l (j+1) := by
  have := later l j
  unfold atTime ticks;omega

theorem window (l n : Nat) : 60<atTime l 0 ∧ atTime l n<date l n := by
  have := enough l 0
  unfold slots at *
  unfold atTime ticks date width checkpoint;omega

end Rule30.LampStop.Sail
