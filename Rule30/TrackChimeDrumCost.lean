import Rule30.TrackChimeDrumTick

/-! The relative schedule has only two channels. The time to the next
arm is a fixed number of head transfers followed by two or three
tail transfers per emitted bit. -/
namespace Rule30.TrackChime.Drum
open HiddenTile.Ivy.Fifo (Word line takeOne cursor table)
open Rotor.Front.Pair.Compass.Queue (body twice)
set_option Elab.async false
set_option maxHeartbeats 300000

def work : Option Bool → Nat
  | some true => 510
  | _ => 511

def send (a : Word) : Option Bool → Word
  | some true => a
  | some false => []
  | none => [false]

def arrival (q : Nat) (w : Word) := (76+value w)*q
def tail (q : Nat) (w : Word) := 8^w.length*q

theorem join (u v : Word) : value (u++v)=value u+8^u.length*value v := by
  induction u with
  | nil => simp [value,body]
  | cons b u ih =>
    rw [List.cons_append,cons,cons,ih,List.length_cons,Nat.pow_succ',
      Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem emptyCost (q : Nat) (a : Word) :
    arrival (8*q) (takeOne a [])=
      arrival q []+18*q+(work none+1)*q+value (send a none)*tail q [] := by
  simp [arrival,tail,work,send,takeOne,value,body,Bool.toNat]
  omega

theorem consCost (q : Nat) (a : Word) (b : Bool) (w : Word) :
    arrival (8*q) (takeOne a (b::w))=
      arrival q (b::w)+18*q+(work (some b)+1)*q+value (send a (some b))*tail q (b::w) := by
  have v : takeOne a (b::w)=w++send a (some b) := by
    cases b <;> simp [takeOne,send]
  rw [v,arrival,arrival,join,cons,tail,List.length_cons,Nat.pow_succ]
  have h (d m n : Nat) : d*(m*8*n)=(m*d)*(8*n) := by
    rw [Nat.mul_assoc m,Nat.mul_left_comm d m,Nat.mul_assoc m]
  rw [h]
  simp only [Nat.add_mul]
  rw [Nat.mul_left_comm (value w) 8,←Nat.mul_assoc 8]
  cases b <;> simp only [work,if_true,Bool.false_eq_true,if_false] <;> omega

theorem cost (q : Nat) (a u : Word) :
    arrival (8*q) (takeOne a u)=
      arrival q u+18*q+(work u.head?+1)*q+value (send a u.head?)*tail q u := by
  cases u with
  | nil => exact emptyCost q a
  | cons b w => exact consCost q a b w

theorem size (q : Nat) (a u : Word) :
    tail (8*q) (takeOne a u)=8^(send a u.head?).length*tail q u := by
  cases u with
  | nil => simp [tail,takeOne,send]
  | cons b w =>
    have e : takeOne a (b::w)=w++send a (some b) := by
      cases b <;> simp [takeOne,send]
    rw [e,tail,tail,List.length_append,List.length_cons,Nat.pow_add,Nat.pow_succ,
      Nat.mul_assoc,Nat.mul_assoc (8^w.length),Nat.mul_left_comm (8^w.length)]
    rfl

def once : Short.Choices where
  one _ := 0
  two _ := 0
  inside _ := Nat.le_refl 0
  ahead _ _ _ := Nat.le_refl 0

variable (p : CTS.Program) (w : Word) (i : Nat)

theorem opening : Ray.launchAt p w once i=arrival (Cone.half p w i) (line p w i) := by
  rw [Ray.launchAt,Cone.left,Cone.start,Cone.stamp _ _ (Cone.ready p w once i),
    Cone.epoch,show once.one i=0 from rfl,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,
    Nat.mul_comm (Cone.half p w i),←Nat.add_mul,arrival]
  unfold Cone.digit value
  congr 1
  omega

theorem sample : Ray.sampleAt p w once i=Ray.launchAt p w once i+14*Cone.half p w i := by
  simp only [Ray.launchAt,Cone.left,Ray.sampleAt,Cone.right,Cone.partner,once]
  omega

theorem scaling : Cone.half p w (i+1)=8*Cone.half p w i := by
  rw [Cone.half,Cone.half,Cone.rank,Cone.rank,
    show 3*(i+1)+13=3*i+13+3 by omega,Nat.pow_add,Nat.mul_comm 8,←Nat.mul_assoc]

theorem upcoming :
    let q := Cone.half p w i
    let a := HiddenTile.Ivy.Fifo.table p i
    let u := line p w i
    Ray.launchAt p w once (i+1)=
      Ray.launchAt p w once i+18*q+(work u.head?+1)*q+value (send a u.head?)*tail q u := by
  rw [opening,opening,scaling,HiddenTile.Ivy.Fifo.tick,cost]

end Rule30.TrackChime.Drum
