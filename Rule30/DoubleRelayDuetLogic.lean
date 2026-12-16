import Rule30.DoubleRelayDuet

/-! One 13-cell instruction computes any Boolean function of the
two independently generated digits and restores the guard. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet
open Two.Feedback Rule30.Packet Routing Routing.Op
set_option Elab.async false

abbrev Opcode := Fin 16
def opcode (h : Test) : Opcode :=
  ⟨(h (false,false)).toNat + 2*(h (true,false)).toNat +
    4*(h (false,true)).toNat + 8*(h (true,true)).toNat,by
      have e (b : Bool) : b.toNat≤1 := by cases b <;> decide
      have := e (h (false,false))
      have := e (h (true,false))
      have := e (h (false,true))
      have := e (h (true,true))
      omega⟩
def bitAt (i : Opcode) (z : Bits) := i.val.testBit (number z)
def control (i : Opcode) : Op :=
  ⟨9,13,[213,871,424,359,1019,3004,1073,1295,1294,1072,3005,1018,358,425,870,212][i.val]!,7⟩
def gate (h : Test) := control (opcode h)
def program (h : Test) (y : Row) := (gate h).load y

theorem decoded (h : Test) (z : Bits) : bitAt (opcode h) z=h z := by
  have c (a b c d : Bool) (z : Bits) :
      (a.toNat+2*b.toNat+4*c.toNat+8*d.toNat).testBit (number z)=
      (if z.1 then if z.2 then d else b else if z.2 then c else a) := by
    cases z;decide +revert +kernel
  rw [bitAt,opcode,c]
  obtain ⟨a,b⟩ := z;cases a <;> cases b <;> rfl

set_option maxHeartbeats 2500000 in
private theorem valid (i : Opcode) : (control i).Safe := by
  constructor <;> decide +revert +kernel

theorem guarded (h : Test) : (gate h).Safe := valid _

set_option maxHeartbeats 4000000 in
private theorem calculated (i : Opcode) (z : Bits) :
    check (control i) 3 (number z+4) 2 ((bitAt i z).toNat+2) 4 := by
  unfold check;cases z;decide +revert +kernel

variable {x y : Row} {h : Test} {n : Nat}

theorem programPins (h : Test) (a : Pins x n y) : Pins (program h x) (13+n) (program h y) :=
  Op.preserve (guarded h) a

theorem Open.use (l : Open x (program h y)) :
    LeftEq (shift (run x 9) (-314)) y ∧ run x 9 (-314)=h (pair x) ∧
      run x 9 (-313)=true := by
  have d := l.data
  have c := calculated (opcode h) (pair x)
  rw [decoded] at c
  have t : (gate h).ticks=9 := rfl
  have w : (gate h).width=13 := rfl
  have a := advance (o:=gate h) (n:=2) (m:=(h (pair x)).toNat+2) (w:=3) (a:=4)
    (v:=number (pair x)+4) (x:=x) (i:= -310) (y:=y) (guarded h) l.1 d c
    (by rw [w,t];decide)
  dsimp only at a
  rw [t,w,show (-310:Int)+↑(9:Nat)-↑(13:Nat)= -314 by decide] at a
  have f (b : Bool) : (b.toNat+2).testBit 0=b ∧ (b.toNat+2).testBit 1=true :=
    by decide +revert +kernel
  exact ⟨a.1,(a.2 0 (by decide)).symm.trans (f (h (pair x))).1,(a.2 1 (by decide)).symm.trans (f (h (pair x))).2⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet
