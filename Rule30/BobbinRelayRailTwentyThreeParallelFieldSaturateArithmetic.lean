import Rule30.BobbinRelayRailTwentyThreeParallelFieldSaturateBoot
import Rule30.BobbinRelayRailTwentyThreeParallelFieldFixedPower

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Attach the countdown to any legal finite prefix of the literal
meter. Its two operands, arithmetic modes, initial carry and the
five later register bits occupy disjoint raw sites. No pulse count
or expected terminal result enters this layout.
-/

namespace Field.Saturate.Arithmetic
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable (a b : Bits) (f : Meter.Program) (c : Bool)
variable (k : Nat) (q : Phase4) (v : Bool) (s : Tape)

def input := Rec.concat (Meter.tape a b f c) (16+800*k) (prefixTape gate (base q v s))

theorem literal (j : Nat) (l : j<16+800*k) :
    input a b f c k q v s j=Meter.tape a b f c j := if_pos l

theorem raw : drop (input a b f c k q v s) (308+800*k)=base q v s := by
  rw [show 308+800*k=16+800*k+292 by omega]
  exact endStock (w:=gate) (Rec.tail _ _ _)

theorem exterior : drop (input a b f c k q v s) (313+800*k)=s := by
  rw [show 313+800*k=308+800*k+5 by omega,Rec.split,raw,base,Rec.tail]

theorem transmitted (h : Meter.Safe a b f c k) :
    Running (Meter.tape a b f c) (16+800*k) (45*k+Meter.value a b f c k) (carries c a b k) := by
  induction k with
  | zero => exact (Meter.launch _ _ _ _).1
  | succ k ih =>
    have g := ih (fun j l => h _ (by omega))
    have d : drop (Meter.tape a b f c) (16+800*k)=
        prefixTape (command (a k) (b k) (f k)) (Meter.supply a b f (k+1)) := by
      rw [Rec.split,(Meter.launch _ _ _ _).2,←Meter.unpack]
      funext i
      rw [drop,Meter.supply,Meter.supply,
        show 0+(800*k+i)/800=k+i/800 by omega,show (800*k+i)%800=i%800 by omega]
    have t := elapsed (Field.execute _ _ _ _) (by omega) g d
    rw [(shape _ _ _).2] at t
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,carries,Meter.value]
    have r := balance (h k (by omega))
    rw [Nat.add_assoc (45*k),←r,←Nat.add_assoc (45*k)]
    exact t

def pending := fillTrace (stack (45*k)) (base q v s)

theorem arrived (h : Meter.Safe a b f c k) :
    let x := steps (input a b f c k q v s) (540*k)
    Running x (16+800*k) (Meter.value a b f c k) (carries c a b k) ∧
    drop x (16+800*k)=install (fillTrace (stack 17) (pending k q v s)) := by
  have g := Machine.Fixed.localState (by omega) (transmitted a b f c k h)
    (y:=input a b f c k q v s) (fun j l => (literal a b f c k q v s j l).symm)
  have t := g.pulses.split.1
  dsimp only
  rw [show 540*k=12*(45*k) by omega]
  refine ⟨g.delay,?_⟩
  rw [Repeat.before,show trace _ _ _=_ from t,
    show drop (input a b f c k q v s) (16+800*k)=prefixTape gate (base q v s)
      from Rec.tail _ _ _,install,reserve,Repeat.unpacked]
  exact shiftStock _ _ _

theorem armed : Stores (fillTrace (stack 17) (pending k q v s)) (phase (phase q (45*k)) 17) v := by
  have p : Stores (base q v s) q v := fun j l => if_pos l
  exact (p.turns (45*k)).turns 17

theorem run (h : Meter.Safe a b f c k) :
    let i := Meter.value a b f c k
    Rule30.run (row (input a b f c k q v s)) (540*k+(216+12*i)) (-96-260*↑k+12*↑i)=
      (v ^^ ((k+i)%4==(q.val+2)%4)) := by
  obtain ⟨u,r⟩ := arrived a b f c k q v s h
  have g := terminal (by omega) u r (armed k q v s)
  let i := Meter.value a b f c k
  have z : ((phase (phase (phase q (45*k)) 17) i).val==1)=((k+i)%4==(q.val+2)%4) := by
    apply Bool.eq_iff_iff.mpr
    simp only [phase,beq_iff_eq]
    omega
  have e (q : Phase4) (b : Bool) :
      (released q b).testBit 4=(b ^^ (q.val==1)) := by decide +revert +kernel
  dsimp only
  rw [show (-96:Int)-260*↑k+12*↑i=
    ↑(540*k+(216+12*i):Nat)-↑(16+800*k+296:Nat) by omega]
  change Machine.sample _ _ _=_
  rw [Machine.ordinary,steps_add]
  exact (g 4 (by decide)).trans ((e _ _).trans (congrArg (v ^^ ·) z))

end Field.Saturate.Arithmetic

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
