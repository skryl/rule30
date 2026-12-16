import Rule30.TrackFlagScale
import Rule30.TrackFlagSeal

/-! A physically checked start at a tick chosen by the external reader.
Along a path depending only on t and fixed constants, one bit authenticates
the length of the emitted word. The ordinary finite parser plus this check
rejects all later launches and every other compiled initial state. -/
namespace Rule30.TrackFlag.Start
open TrackBeacon
open DoubleRelay.Bobbin
open Fixed (counted marked probe)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

def base (P : Word) := 3*13246+3*P.length+14
def level (q t : Nat) := (t/(2*Schedule.round q)).log2
def site (q : Nat) (P : Word) (t : Nat) : Int := 13245+↑((level q t-base P)/6)+↑t

/-- This condition can be checked at one clock tick. It contains
no absolute date of a genuine launch. -/
def test (a : Mount) (P v : Word) (t : Nat) :=
  (∃j,t=a.frozen.P*j) ∧
  level a.q t=base P+6*(Weave.input v).length ∧
  run a.x t (site a.q P t)=true ∧
  reads a.frozen (frame a.x t) 0 P (Weave.input v)=true

variable {q : Nat} {b : Bool} {P u v : Word} {t : Nat}

theorem position (g : level q t=base P+6*(Weave.input v).length) :
    site q P t=probe v+↑t := by
  rw [site,g,probe]
  omega

theorem scaled (a : Mount) (j : Nat) :
    level a.q (a.frozen.P*j)=(2^(3*(a.d+1))*j).log2 := by
  change (a.stride*2^(3*(a.d+1))*j/a.stride).log2=_
  rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ (by have := a.width;omega)]

theorem square (h : P≠[]) (q : Nat) (b : Bool) (u v : Word) :
    level q ((marked q b u).launchAt P v)=
      base P+3*((Weave.input u).length+(Weave.input v).length) := by
  let a := marked q b u
  have e : a.d=13245+(Weave.input u).length := by
    change 13243+_+2=_
    omega
  change level a.q (a.launchAt P v)=_
  rw [Mount.launchAt,scaled,Scale.msb h,e,base]
  omega

theorem accepted (h : P≠[]) (q : Nat) (b : Bool) (u : Word) :
    let a := marked q b u
    test a P u (a.launchAt P u) := by
  intro a
  have d : level a.q (a.launchAt P u)=base P+6*(Weave.input u).length := by
    have e := square h q b u u
    change level q ((marked q b u).launchAt P u)=_
    omega
  refine ⟨⟨_,rfl⟩,d,?_,?_⟩
  · rw [position d]
    change a.frozen.row (age a.frozen 0 P (Weave.input u)) (probe u)=true
    rw [Mount.replica _ _ _ (by unfold probe;omega)]
    exact (Fixed.aligned q b u u).mpr rfl
  exact (decoded a.frozen 0 0 P P (Weave.input u) (Weave.input u)).mpr ⟨rfl,rfl,rfl⟩

theorem measured (f : test (marked q b u) P v t) :
    (Weave.input v).length=(Weave.input u).length := by
  obtain ⟨⟨j,rfl⟩,d,e,_⟩ := f
  let a := marked q b u
  rw [position d] at e
  change a.frozen.row j (probe v)=true at e
  rw [Mount.replica _ _ _ (by unfold probe;omega)] at e
  exact (Fixed.aligned q b u v).mp e

theorem anchored (h : P≠[]) (f : test (marked q b u) P v t) :
    t=(marked q b u).launchAt P v := by
  have n := measured f
  obtain ⟨⟨j,rfl⟩,d,_,r⟩ := f
  let a := marked q b u
  change reads a.frozen (a.frozen.row j) 0 P (Weave.input v)=true at r
  have g : level a.q (a.frozen.P*j)=base P+6*(Weave.input v).length := d
  rw [scaled,base] at g
  have e : a.d=13245+(Weave.input u).length := by
    change 13243+_+2=_
    omega
  have p := Scale.exactTime h r
  have z : j≠0 := by
    intro w
    rw [w,Nat.mul_zero,Nat.log2_zero] at g
    omega
  have low := Nat.log2_self_le z
  have high : j<2^(j.log2+1) := (Nat.log2_lt z).mp (Nat.lt_succ_self _)
  have pos := Nat.two_pow_pos (3*(a.d+1))
  have l := Nat.mul_le_mul_left (2^(3*(a.d+1))) low
  have m := Nat.mul_lt_mul_of_pos_left high pos
  rw [←Nat.pow_add] at l m
  have f := Nat.ne_of_gt (Nat.mul_pos pos (Nat.pos_of_ne_zero z))
  have y := (Nat.le_log2 f).mpr l
  have x := (Nat.log2_lt f).mpr m
  exact congrArg (a.frozen.P*·) (p (by omega))

theorem unique (h : P≠[]) (m n : Nat) :
    test (marked q b (counted m)) P (counted n) t ↔
      n=m ∧ t=(marked q b (counted m)).launchAt P (counted m) := by
  constructor
  · intro v
    have e := measured v
    rw [Weave.length,Weave.length] at e
    have d : n=m := Fixed.determined.mp (by omega)
    subst n
    exact ⟨rfl,anchored h v⟩
  rintro ⟨rfl,rfl⟩
  exact accepted h q b _

end Rule30.TrackFlag.Start
