import Rule30.TwoRenewCompareGate

/-!
Two arrivals for one comparison. Each can be changed independently
on the running row by toggling one cell. The untouched control tape
is still the same at the following device boundary.
-/
namespace Rule30.Two.Renewal.Compare
open Feedback Feedback.Five Feedback.Five.Latch Control Recurrent
open Packet Routing Routing.Op

private def base (side : Bool) := if side then 184645 else 165510
private def short (side : Bool) : Op := ⟨13,18,base side,10⟩
private def front (r : Row) : Row := fun i => r (i-1)

private theorem protected18 (side : Bool) : (short side).Safe := by
  constructor <;> decide +revert +kernel

private theorem valid (side b : Bool) : (Dense.cmd (opcode (index side b))).Safe := by
  apply Dense.shielded
  decide +revert +kernel

private theorem shifted (r : Row) (side b : Bool) (j : Int) :
    (short side).turn (front r) j=(Dense.cmd (opcode (index side b))).turn r j := by
  change run (fun i => r (i-1)) 13 (j+13-18)=run r 13 (j+13-19)
  rw [translate,show j+13-18-1=j+13-19 by omega]

private theorem pin {x y : Row} {side b : Bool}
    (h : LeftEq x ((Dense.cmd (opcode (index side b))).load y)) :
    x (-1)=b ∧ LeftEq (toggle x (-1)) ((Dense.cmd (opcode (index side (!b)))).load y) := by
  obtain ⟨p,k⟩ := readied (valid side b) h
  have data : Has x (-19) 19 (opcode (index side b)) := p
  refine ⟨(data 18 (by decide)).symm.trans (by cases side <;> cases b <;> rfl),?_⟩
  have f : (short side).Present (front x) := by
    intro i hi
    change i<18 at hi
    change (base side).testBit i=x (-18+i-1)
    rw [show (-18:Int)+i-1= -19+i by omega]
    exact (Has.replace data (m:=18) (b:=base side) (by decide)
      (by cases side <;> cases b <;> decide) i hi)
  have e : LeftEq (front x) (front (toggle x (-1))) := by
    intro i hi
    rw [front,front,toggle,if_neg (by omega)]
  have z : (Dense.cmd (opcode (index side (!b)))).Present (toggle x (-1)) := by
    have m := changed data 18
    rw [show (-19 : Int)+↑(18:Nat)= -1 by decide,
      show opcode (index side b) ^^^ (1 <<< 18)=opcode (index side (!b)) by
        cases side <;> cases b <;> decide] at m
    exact m
  have r := ready (valid side (!b)) y
  intro i hi
  apply recover (valid side (!b)) (n:=(-i).toNat) z r.1 _ i (by omega) hi
  intro j _ hj
  have v := shield (protected18 side) f e j hj
  rw [shifted x side b,shifted _ side (!b),k j hj] at v
  exact v.symm.trans (r.2 j hj).symm

variable {x y : Row} {s : State} {side a b : Bool}

theorem literal (h : (loadBit side b).Live x y s) :
    x (-1)=b ∧ (loadBit side (!b)).Live (toggle x (-1)) y s := by
  have c := pin (side:=side) (b:=b) (y:=Dense.load (tail (index side b)) y) h.base
  refine ⟨c.1,?_,?_⟩
  · have e : tail (index side b)=tail (index side (!b)) := by cases side <;> cases b <;> rfl
    rw [e] at c
    exact c.2
  intro i l
  rw [toggle,if_neg (by omega)]
  exact h.data i l

theorem wires (h : (bitGate a b).Live x y s) :
    run x 26 (-13)=a ∧ run x 78 (-37)=b := by
  have e := h.split.2
  have p := (literal e.split.1).1
  have q := (literal e.split.2).1
  rw [←frame_add,load_cost] at q
  exact ⟨p,q⟩

theorem interveneX {v w : Bool} (h : (bitGate a b).Live x y (level w v)) :
    Held (frame (toggle (frame x 2) (-1)) 8) y (level w (v && ((!a)==b))) := by
  obtain ⟨_,c⟩ := literal h.split.2.split.1
  have d : ((loadBit false (!a)).seq (loadBit true b)).Live
      (toggle (frame x 2) (-1)) y ((op 0).action (level w v)) := by
    unfold Device.Live
    rw [show ((loadBit false (!a)).seq (loadBit true b)).tape=
        (loadBit false (!a)).tape++(loadBit true b).tape by rfl,Device.tape_append]
    exact c
  have r := Device.run _ d
  rw [show ((loadBit false (!a)).seq (loadBit true b)).tape.length=8 by
    change Device.cost _=8
    rw [Device.cost_seq,load_cost,load_cost]] at r
  rw [←bit_law]
  exact r

theorem interveneY {v w : Bool} (h : (bitGate a b).Live x y (level w v)) :
    Held (frame (toggle (frame x 6) (-1)) 4) y (level w (v && (a==(!b)))) := by
  have c := (literal h.split.2.split.2).2
  rw [←frame_add,load_cost] at c
  have r := Device.run _ c
  rw [show (loadBit true (!b)).tape.length=4 from load_cost _ _] at r
  rw [←bit_law]
  exact r

end Rule30.Two.Renewal.Compare
