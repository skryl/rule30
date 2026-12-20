import Rule30.TrackSpoolFeedback

/-! A fixed-period encoding of the depth family with one end mark.
On every scheduled row the end mark is the first high on a regular
set of guard rays. Its location is unchanged across the observations
in the right-moving frame. -/
namespace Rule30.TrackSpool.Depth
open HiddenTile.Ivy.Fifo (Word)
open Front
set_option Elab.async false
set_option maxHeartbeats 1200000

def tagged (d : Nat) (z : Int) (bs : Word) (i : Int) :=
  if i=center d z bs.length+1 then true else install d z bs i
def width (d n : Nat) := 10*radius d*(n+1)
def patch (d : Nat) (f : Nat → Nat) (bs : Word) :=
  List.ofFn fun i : Fin (f bs.length) => tagged d 252 bs i.val
def board (d : Nat) (f : Nat → Nat) : Encoding :=
  ⟨Lanes.left,Lanes.right,fun _ => 0,patch d f⟩
def encoding (d : Nat) := board d (width d)

theorem amount (d n : Nat) :
    center d 252 n+1<↑(width d n) ∧ (width d n)%5=0 := by
  have t := tall d
  unfold width center pitch
  rw [Nat.mul_succ,Int.natCast_add,Int.natCast_mul,Int.natCast_mul,show (↑(10:Nat):Int)=10 from rfl]
  constructor
  · omega
  rw [Nat.mul_assoc]
  omega

theorem build (d : Nat) (f : Nat → Nat) (bs : Word)
    (hf : f bs.length=width d bs.length) : (board d f).row bs=tagged d 252 bs := by
  have q := amount d bs.length
  have a := lower d 252 bs.length
  funext i
  simp only [Encoding.row,board,patch,List.length_ofFn]
  split
  · rename_i l
    rw [Lanes.leftBit,tagged,if_neg (by omega),left _ _ _ _ (by omega),Pulse.base]
    apply decide_eq_decide.mpr
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    omega
  rw [Lanes.rightBit,tagged,if_neg (by omega),right _ _ _ _ (by omega),Pulse.base]
  apply decide_eq_decide.mpr
  omega

theorem installedCode (d : Nat) (bs : Word) : (encoding d).row bs=tagged d 252 bs :=
  build d (width d) bs rfl

theorem gap {i n : Nat} (d : Nat) (z : Int) (l : i<n) :
    center d z i+pitch d≤center d z n := by
  have h := Int.mul_le_mul_of_nonneg_left
    (show (i:Int)+1≤n by omega) (Int.le_of_lt (positive d))
  unfold center
  rw [Int.mul_add,Int.mul_one] at h
  omega

theorem safe (d : Nat) (z : Int) (bs : Word) : Ready (tagged d z bs) d z bs := by
  intro i b h j a e
  have l : i<bs.length := (List.getElem?_eq_some_iff.mp h).choose
  have g := gap d z l
  have t := tall d
  rw [tagged,if_neg (by unfold pitch at g;omega)]
  exact ready d z bs i b h j a e

def flag (x : Row) (d : Nat) (z : Int) (t i : Nat) := x (center d z i+1+t)

theorem rawGuard (d : Nat) (z : Int) (bs : Word) (i : Nat) (l : i≤bs.length) (j : Int)
    (a : center d z i+1≤j) (r : j≤center d z i+↑(radius d)) :
    install d z bs j=Pulse.base (center d z i) j := by
  by_cases h : i=bs.length
  · subst i
    rw [right _ _ _ _ (by omega),Pulse.base,Pulse.base]
    apply decide_eq_decide.mpr
    unfold center pitch
    rw [Int.mul_assoc]
    omega
  have m : i<bs.length := by omega
  have v := ready d z bs i bs[i] (List.getElem?_eq_getElem m)
  rw [v _ (by omega) r,Front.initial,Window.setAt,if_neg (by omega)]

theorem endGuard (d : Nat) (z : Int) (bs : Word) {i t : Nat}
    (l : i≤bs.length) (p : t≤horizon d) (u : t%5=0) :
    flag (run (tagged d z bs) t) d z t i=decide (i=bs.length) := by
  have v : 2*t+1≤radius d := by unfold radius;omega
  have k (j : Int) (a : center d z i+1<j) (r : j≤center d z i+↑(radius d)) :
      tagged d z bs j=Pulse.base (center d z i) j := by
    have f : j≠center d z bs.length+1 := by
      rcases Nat.eq_or_lt_of_le l with e|e
      · subst i;omega
      have g := gap d z e
      unfold pitch at g;omega
    rw [tagged,if_neg f,rawGuard _ _ _ _ l _ (by omega) r]
  have h := Lanes.leading k t (by omega)
  have g : run (Pulse.base (center d z i)) t (center d z i+1+t)=false := by
    rw [Pulse.travel,Pulse.base,decide_eq_false];omega
  rw [g,Bool.xor_false,tagged,rawGuard _ _ _ _ l _ (by omega) (by omega),
    show Pulse.base (center d z i) (center d z i+1)=false from by
      rw [Pulse.base,decide_eq_false];omega,
    Bool.xor_false] at h
  rw [flag,h]
  rcases Nat.eq_or_lt_of_le l with e|e
  · subst i;rw [if_pos rfl,decide_eq_true rfl]
  have f := gap d z e
  have a := positive d
  rw [if_neg (by omega),decide_eq_false (by omega)]

end Rule30.TrackSpool.Depth
