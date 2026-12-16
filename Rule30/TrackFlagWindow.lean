import Rule30.TrackFlagScale
import Rule30.TrackFlagTrailer

/-! At every possible canonical start of the universal interpreter,
the single retained bit tells whether its complete input is the one
installed on the literal tape. The scan is earlier than these starts.
All times here use the ordinary Mount stride. -/
namespace Rule30.TrackFlag.Scanner
open TrackBeacon (age Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Twin.Fixed (P nonempty)
open Fixed (counted)
set_option Elab.async false
set_option maxHeartbeats 1900000

def grade (j : Nat) := 3*(size.val+8*j)+14

theorem aligned (j : Nat) : start j=2^(grade j)*262144 := by
  rw [start,show 24*j+offset=grade j+18 by unfold grade offset;omega,
    Nat.pow_add (2:Nat) (grade j) 18]

theorem launchBit (a : Mount) (v : Word) :
    (age a.device 0 P (Weave.input v)).log2=grade v.length := by
  have e := Scale.msb nonempty a.device 0 (Weave.input v) 0
  rw [Nat.pow_zero,Nat.one_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Weave.length] at e
  rw [grade,size.property]
  exact e

variable {a : Mount} {j z t : Nat}

theorem interval (g : a.q<524288) (e : z.log2=grade j) :
    last j<a.stride*z ∧ a.stride*z<start (j+1) := by
  have v : z≠0 := by
    intro h
    rw [h,Nat.log2_zero,grade] at e
    omega
  have l := (Nat.le_log2 v).mp (Nat.le_of_eq e.symm)
  have hi := (Nat.log2_lt v).mp (show z.log2<grade j+1 by omega)
  rw [Nat.pow_succ] at hi
  have r := Nat.mul_le_mul a.width l
  have w : a.stride≤2199023255552 := by
    unfold Mount.stride Schedule.round Schedule.period
    omega
  have y := Nat.mul_le_mul_right z w
  have p := Nat.two_pow_pos (grade j)
  rw [last,next,aligned]
  omega

theorem openBit {q : Nat} {b : Bool} {u : Word}
    (e : last j<t) (g : t<start (j+1)) :
    remember (loaded q b u).x t=true ↔ j=u.length := by
  rw [held _ e g,once]
  exact ⟨fun v => by rw [←identity j,v,identity],fun v => by rw [v]⟩

theorem atStart (q : Nat) (g : q<524288) (b : Bool) (u v : Word) :
    let a := loaded q b u
    remember a.x (a.start P v)=true ↔ v.length=u.length := by
  intro a
  have d := interval (a:=a) g (launchBit a v)
  exact openBit d.1 d.2

theorem compare (q : Nat) (g : q<524288) (b : Bool) (m n : Nat) :
    let a := loaded q b (counted m)
    remember a.x (a.start P (counted n))=true ↔ n=m :=
  (atStart q g b (counted m) (counted n)).trans Fixed.determined

end Rule30.TrackFlag.Scanner
