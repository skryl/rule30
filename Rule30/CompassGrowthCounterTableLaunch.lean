import Rule30.CompassGrowthCounterTable

/-!
One early calibration scan obtains the active distance. The
launch date is then given by a closed formula, with no trial
of candidate configurations.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table
open Ruler (frame)
open Scale.Fresh (Ready scan scanned)

variable {k : Nat} (p : Program k)

def distance (z : Row) (w k m : Nat) :=
  let t := pulse k w m
  (-(w:Int)-scan (frame z t) (-↑w) t).toNat

def finish (d : Nat) := (d-3)/2+1

def waitFor (z : Row) (w : Nat) (c : State k) :=
  let m := total c
  let d := distance z w k m
  let b := radix k w m
  b*pack b c.pc.val m d+(finish d-amount p c)

def launch (z : Row) (w : Nat) (c : State k) : Window :=
  let t := waitFor p z w c
  ⟨frame z t,w+2*t⟩

variable {z : Row} {w : Nat} (h : Ready z (-(w:Int)))

def tape (h : Ready z (-(w:Int))) (k m : Nat) : Tally.Board where
  e := h.train
  i := level k m
  room := by
    have a := (h.train.bounds (level k m)).1
    unfold level at *
    omega

def track (h : Ready z (-(w:Int))) (k m : Nat) : Track where
  d := ⟨tape h k m,0,Nat.zero_le _⟩
  n := (m+1)/2
  room := by
    have a := (h.train.bounds (level k m)).1
    change 2*((m+1)/2)≤(h.train.distance (level k m)-3)/2
    unfold level at *
    omega

theorem period (h : Ready z (-(w:Int))) (k m : Nat) :
    pulse k w m=h.train.spacing (level k m) := by
  rw [pulse,Nat.pow_add,HeadContact.Train.spacing]
  have e : h.train.period=2^w := by
    change 2^(- -(w:Int)).toNat=2^w
    simp
  rw [e]

theorem calibration (h : Ready z (-(w:Int))) (k m : Nat) :
    distance z w k m=h.train.distance (level k m) := by
  rw [distance,period h]
  have f : scan (frame z (h.train.spacing (level k m))) (-↑w) (h.train.spacing (level k m))=
      -(w:Int)-↑(h.train.distance (level k m)) := scanned h.train _
  rw [f];omega

theorem enough (h : Ready z (-(w:Int))) (k m : Nat) :
    let d := distance z w k m
    2*m+4<d ∧ d<radix k w m ∧ finish d<pulse k w m := by
  dsimp only
  rw [calibration h,radix,period h]
  obtain ⟨l,u⟩ := h.train.bounds (level k m)
  unfold level finish at *
  omega

theorem duration (h : Ready z (-(w:Int))) (c : State k) :
    let t := waitFor p z w c
    let d := distance z w k (total c)
    pulse k w (total c)<t ∧
      header k (w+2*t)=⟨w,c.pc.val,total c,d⟩ := by
  let a := pulse k w (total c)
  let b := radix k w (total c)
  let d := distance z w k (total c)
  obtain ⟨_,g,e⟩ := enough h k (total c)
  have f : k<a ∧ total c<a := by
    have l : w+level k (total c)<a := Nat.lt_two_pow_self
    refine ⟨payload_fit k w _,?_⟩
    unfold level at l
    omega
  have u : c.pc.val≤k := Nat.le_of_lt_succ c.pc.isLt
  have m : b=2*a := rfl
  have r : 0<pack b c.pc.val (total c) d := by
    have o := pack_size (show c.pc.val<b by omega) (show total c<b by omega)
      (show d<b from g)
    exact Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) o.1
  have y : b≤b*pack b c.pc.val (total c) d := Nat.le_mul_of_pos_right _ r
  have i : a<b*pack b c.pc.val (total c) d+(finish d-amount p c) := by omega
  exact ⟨i,unpack u g (Nat.lt_of_le_of_lt (Nat.sub_le _ _) e)⟩

theorem contact (h : Ready z (-(w:Int))) (c : State k) :
    let d := distance z w k (total c)
    let s := finish d-amount p c
    let q := track h k (total c)
    Stop.Live q (launch p z w c).data false s := by
  let m := total c
  let b := radix k w m
  let d := distance z w k m
  let q := track h k m
  let s := finish d-amount p c
  let u := pack b c.pc.val m d
  have e : finish d=q.finish 0 := by
    unfold d
    rw [calibration h];rfl
  have n : q.finish 0=q.start 0+2*((m+1)/2) := q.size 0
  have o : amount p c≤m := bounds p c
  have a : Stop.Valid q (u-1) (.move 0 false s) := by
    refine ⟨?_,Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_eq e),fun _ => ⟨rfl,rfl⟩⟩
    unfold s
    omega
  have positive : 0<u := by
    have v : 2*m+4<d := (enough h k m).1
    unfold u pack
    omega
  have coeff : Stop.launch (u-1) 0 false=2*u := by simp [Stop.launch];omega
  have g := Stop.gate q (u-1) a
  have j : q.period 0=pulse k w m := (period h k m).symm
  have date : q.period 0*Stop.launch (u-1) 0 false=b*u := by
    rw [coeff,j,←Nat.mul_assoc,Nat.mul_comm _ 2];rfl
  rw [Stop.row,Stop.time,date] at g
  exact g

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table
