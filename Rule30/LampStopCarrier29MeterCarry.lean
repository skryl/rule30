import Rule30.LampStopCarrier29MeterPayload

/-! A generated carry into the four-unit digit toggles an independently chosen payload in one tick. -/
namespace Rule30.LampStop.Carrier29.Meter
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048
open Arithmetic

def sweep : Nat → Nat
  | 0 => 1
  | t+1 => rawTick (clock t) (sweep t)

theorem packed (t j : Nat) (l : j<715) :
    turn t seed j=(sweep t).testBit j := by
  induction t generalizing j with
  | zero =>
    rw [turn,sweep,id_eq,seed]
    cases j with
    | zero => rfl
    | succ j =>
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1<2^1)
        (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp
  | succ t ih =>
    change Arithmetic.act (drive t) (turn t seed) j=_
    rw [sweep,Arithmetic.act,rawTick,Nat.testBit_mod_two_pow,
      decide_eq_true l,Bool.true_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_or,
      Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,ih _ l]
    congr 1
    match j with
    | 0 => rw [Arithmetic.drive,drive];cases clock t <;> rfl
    | 1 =>
      rw [Arithmetic.drive,ih _ (by decide),drive]
      cases clock t <;> cases (sweep t).testBit 0 <;> rfl
    | j+2 =>
      have z (k : Nat) (l : k≤3) : k.testBit (j+2)=false := by
        apply Nat.testBit_lt_two_pow
        exact Nat.lt_of_lt_of_le (by omega : k<2^2)
          (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Arithmetic.drive,ih _ (by omega),ih _ (by omega),
        z _ (by split <;> first | decide | split <;> decide)]
      simp


theorem index_of {i j : Nat} (f : ∀n : Fin j, turn (29*2^i) seed n.val=seed n.val)
    (s : turn (29*2^i) seed j=true) (g : 0<j) : tap i=j := by
  rw [←state] at f s
  rcases Nat.lt_trichotomy (meter.tap i) j with lt|eq|gt
  · have u := f ⟨meter.tap i,lt⟩
    change mask (meter.state (2^i)) (meter.tap i)=seed (meter.tap i) at u
    rw [mask,meter.high] at u
    exact False.elim ((by decide : ∀b : Bool,(true ^^ b)≠b) _ u)
  · exact eq
  · have v := meter.prior i j gt
    rw [mask,v,seed,decide_eq_false (by omega)] at s
    contradiction

theorem fourth : tap 2=9 := by
  apply index_of
  · intro j
    exact (packed 116 j.val (by omega)).trans
      ((show ∀j : Fin 9,(sweep 116).testBit j.val=seed j.val by decide +kernel) j)
  · exact (packed 116 9 (by decide)).trans (by decide +kernel)
  · decide

variable {x : Row} {n : Nat} {b : Bool} {u v : List Bool}

theorem three (h : Contact x n 2 3) (d : x (sink n 2)=value 2 3 b) :
    x (sink n 2)=b ∧ frame x 1 (sink n 2)=b := by
  have low := h.2 8 (by rw [fourth];decide)
  have high := h.2 9 (by rw [fourth];decide)
  have s : x (sink n 2)=b := by
    rw [d,value,fourth]
    have e : turn 2 seed 10=false ∧ turn 87 seed 10=false := by rw [packed _ 10 (by decide),packed _ 10 (by decide)];decide +kernel
    rw [e.1,show 29*3=87 by decide,e.2,Bool.xor_false,Bool.xor_false]
  have p : turn 87 seed 8=false ∧ turn 87 seed 9=false := by rw [packed _ 8 (by decide),packed _ 9 (by decide)];decide +kernel
  rw [strip,show 29*3=87 by decide,p.1] at low
  rw [strip,show 29*3=87 by decide,p.2] at high
  refine ⟨s,?_⟩
  rw [Three.drift x 0,Ruler.origin,s,
    show sink n 2+1= -↑(n+9:Nat) by unfold sink;rw [fourth];omega,
    show sink n 2+2= -↑(n+8:Nat) by unfold sink;rw [fourth];omega,low,high]
  simp

theorem four (h : Contact x n 2 4) (d : x (sink n 2)=value 2 4 b) :
    x (sink n 2)=b ∧ frame x 1 (sink n 2)=(!b) := by
  have s : x (sink n 2)=b := by
    rw [d,value,fourth]
    have e : turn 2 seed 10=false ∧ turn 116 seed 10=false := by rw [packed _ 10 (by decide),packed _ 10 (by decide)];decide +kernel
    rw [e.1,show 29*4=116 by decide,e.2,Bool.xor_false,Bool.xor_false]
  have a : Contact x n 2 (2^2*1) := h
  refine ⟨s,?_⟩
  rw [a.write (Nat.le_refl 2),s]
  cases b <;> rfl

theorem eighth : tap 3=12 := by
  apply index_of
  · intro j
    exact (packed 232 j.val (by omega)).trans
      ((show ∀j : Fin 12,(sweep 232).testBit j.val=seed j.val by decide +kernel) j)
  · exact (packed 232 12 (by decide)).trans (by decide +kernel)
  · decide

theorem Contact.residue {i j k q : Nat} (h : Contact x n i k)
    (e : k=j+2^(i+1)*q) : Contact x n i j := by
  rw [e] at h
  exact ⟨h.1,fun z l => (h.2 _ l).trans (periodic i j q _ l)⟩

theorem value_residue {i j k q : Nat} (l : tap i+1<tap (i+1))
    (e : k=j+2^(i+1)*q) : value i k b=value i j b := by
  rw [e]
  clear e
  induction q with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ q ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    have p := meter.same honest (j+2^(i+1)*q) (i+1)
    rw [state,state] at p
    rw [←ih,value,value,p _ l]

theorem carry_mod (b : Bool) (e : (u++false::v).count true%8=3) :
    let w := u++false::v
    let t := date (pad 2 w)
    let j := target w 2
    let z := frame (load w 2 b) t
    let y := frame (edit u v 2 b) (remaining u v 2)
    z j=b ∧ frame z 1 j=b ∧ y j=b ∧ frame y 1 j=(!b) := by
  have a := seen (u++false::v) 2 b
  have c := payload (u++false::v) 2 b
  have d := raised u v 2 b
  have f := altered u v 2 b
  have z : tap 2+1<tap (2+1) := by
    rw [fourth,show (2:Nat)+1=3 by decide,eighth]
    decide
  let k := (u++false::v).count true/8
  have g : (u++false::v).count true=3+2^(2+1)*k := by
    change _=3+8*k
    unfold k
    omega
  have h : (u++false::v).count true+1=4+2^(2+1)*k := by omega
  rw [value_residue z g] at c
  rw [value_residue z h] at f
  have r := three (a.residue g) c
  exact ⟨r.1,r.2,four (d.residue h) f⟩

end Rule30.LampStop.Carrier29.Meter
