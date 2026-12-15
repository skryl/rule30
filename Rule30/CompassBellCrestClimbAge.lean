import Rule30.CompassBellCrestClimbStats

/-!
Two exceptional line lengths followed by a constant stride.
Elapsed comparison count inverts by one division. The reader
needs neither the encoded comparisons nor their outcomes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb.Path
open Pulse (Word)
open Plan (Target)
open Padded (span)
open Watched (alarm)

def age (w : Word) (n : Nat) :=
  if n=0 then 0 else if n=initialLength w then 1
  else 2+(n-(initialLength w+secondLength w))/stride w

theorem elapsed (w : Word) (d : Nat) :
    series.elapsed w (d+2)=initialLength w+secondLength w+d*stride w := by
  induction d with
  | zero =>
    rw [Series.next,Series.next,secondLine,firstLine,Nat.zero_mul,Nat.add_zero]
    exact congrArg (·+secondLength w) (Nat.zero_add _)
  | succ d ih =>
    rw [show d+1+2=d+2+1 by omega,Series.next,more,ih,Nat.succ_mul,Nat.add_assoc]

theorem inverse (w : Word) (d : Nat) : age w (series.elapsed w d)=d := by
  have g : 0<initialLength w := Nat.add_pos_left (by decide) _
  have e : 0<secondLength w := Nat.add_pos_left (by decide) _
  match d with
  | 0 => rw [age,if_pos (show series.elapsed w 0=0 from rfl)]
  | 1 =>
    rw [Series.next,firstLine,show series.elapsed w 0=0 from rfl,Nat.zero_add,age,
      if_neg (by omega),if_pos rfl]
  | d+2 =>
    rw [elapsed,age,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left,
      Nat.mul_div_cancel _ (positive w),Nat.add_comm]

def render (w : Word) (d : Nat) : target.Frame :=
  ⟨position w d,List.ofFn fun i : Fin (span target w d) => readSlot w d i.val⟩

theorem correct (w : Word) (d : Nat) : render w d=current w d := by
  have u : (render w d).cells=(current w d).cells := by
    apply List.ext_getElem (by simp only [render,List.length_ofFn,current,Padded.width])
    intro i _ l
    have g := readAt w d i
    rw [List.getElem?_eq_getElem l] at g
    simp only [render,List.getElem_ofFn]
    exact g.symm
  change Target.Frame.mk (position w d) (render w d).cells=_
  rw [positionAt,u]

def decode (z : Word × Nat) := render z.1 (age z.1 z.2)
def read (v : Word) := (Dial.recover v).map decode

theorem decoded (w : Word) (d : Nat) :
    decode (w,series.elapsed w d)=current w d := by
  simp only [decode,inverse,correct]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb.Path
