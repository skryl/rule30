import Rule30.CompassQuery

/-!
A finite-state machine realizes each backward column computation.
Composing these machines yields a periodic initial control tape for
any repeating list of commands.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Driver
open Motion (Tape)
open FiniteDriver (Machine joint)
open Dispatch (makeColumn)

def undo (a b : Bool) : Machine where
  state := joint (FiniteDriver.bit a) (FiniteDriver.bit b)
  out s v := localRule v s.1 s.2
  next s v := (localRule v s.1 s.2,s.1)

theorem undo_eq (f : Tape) (u : Tape) (e : ∀ i, u i=localRule (f (i+2)) (f (i+1)) (f i)) :
    (undo (f 1) (f 0)).run u=fun i => f (i+2) := by
  let m := undo (f 1) (f 0)
  have h (i : Nat) : m.history u i= (show m.state.Val from (f (i+1),f i)) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Machine.history,ih,e]
      change (localRule (localRule _ _ _) _ _,_) = _
      simp [localRule,Bool.xor_assoc]
  funext i
  change m.run u i=_
  rw [Machine.run,h,e]
  change localRule (localRule _ _ _) _ _=_
  simp [localRule,Bool.xor_assoc]

def rewind (a b : Tape) : Nat → Machine
  | 0 => Machine.identity
  | k+1 => (rewind a b k).comp (undo (a k) (b k))

theorem rewind_eq (v : Nat → Tape) (n : Nat)
    (step : ∀ i t, t<n →
      v (i+2) (t+1)=localRule (v (i+2) t) (v (i+1) t) (v i t)) :
    (rewind (v 1) (v 0) n).run (fun i => v (i+2) n)=fun i => v (i+2) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rewind,Machine.combine,
        undo_eq (fun i => v i n) _ (fun i => step i n (by omega))]
    exact ih (fun i t lt => step i t (by omega))

theorem realize (v : Nat → Tape) (u : Tape) (n : Nat)
    (form : ∀ i, v (i+2)=makeColumn n (u i) (v (i+1)) (v i)) :
    (rewind (v 1) (v 0) n).run u=fun i => v (i+2) 0 := by
  have h := rewind_eq v n (fun i t lt => by
    rw [form i,Dispatch.makeColumn.step _ _ _ _ lt]; rfl)
  have e : (fun i => v (i+2) n)=u := by
    funext i
    rw [form i,Dispatch.makeColumn.end_at]
  rw [e] at h
  exact h

def busPrefix (n : Nat) :=
  if n<8 then (240:Nat).testBit (7-n) else stock 57 (7-n)

def busCode := (Machine.delay busPrefix 938).comp
    (rewind (fun t => stock (57+t) (-930)) (fun t => stock (57+t) (-929)) 808)

theorem bus_ok (w : Tape) : busCode.run w=bus w := by
  have r := realize (cable w) w 808 (fun i => by rw [cable])
  rw [show cable w 0=(fun t => stock (57+t) (-929)) by rw [cable],
      show cable w 1=(fun t => stock (57+t) (-930)) by rw [cable]] at r
  rw [busCode,Machine.combine,r]
  funext i
  rw [Machine.delay_ok,bus,busPrefix]
  split <;> split <;> first | omega | rfl

def armCode := (MotionDriver.load Sensor.pad).comp
  ((MotionDriver.emit Sensor.readout).comp ((Fork.compile Fork.script).comp busCode))

theorem arm_ok (w : Tape) : armCode.run w=arm w := by
  rw [armCode,Machine.combine,MotionDriver.load_ok,Machine.combine,MotionDriver.emit_ok,
    Machine.combine,Fork.compile_ok,bus_ok]
  rfl

def passCode (a : Bool) :=
  (Machine.delay (card a) 940).comp
      (rewind (fun t => stock t (-940)) (fun t => stock t (-939)) 820)

theorem pass_ok (a : Bool) (w : Tape) : (passCode a).run w=pass a w := by
  have r := realize (spool w) w 820 (fun i => by rw [spool])
  rw [show spool w 1=(fun t => stock t (-940)) by rw [spool],
      show spool w 0=(fun t => stock t (-939)) by rw [spool]] at r
  rw [passCode,Machine.combine,r]
  funext i
  rw [Machine.delay_ok,pass]

def nandCode (a : Bool) :=
  (Machine.delay (fun i => if i=1 then !a else false) 3).comp
    ((rewind (fun t => (if a then 12 else 10 : Nat).testBit t)
             (fun t => (if a then 10 else 21 : Nat).testBit t) 5).comp armCode)

theorem nand_ok (a : Bool) (w : Tape) : (nandCode a).run w=contact a w := by
  have r := realize (put a w) (arm w) 5 (fun i => by rw [put])
  rw [show put a w 1=(fun t => (if a then 12 else 10 : Nat).testBit t) by rw [put],
      show put a w 0=(fun t => (if a then 10 else 21 : Nat).testBit t) by rw [put]] at r
  rw [nandCode,Machine.combine,Machine.combine,arm_ok,r]
  funext i
  rw [Machine.delay_ok]
  match i with
  | 0 | 1 | 2 => cases a <;> rfl
  | i+3 =>
    rw [if_neg (by omega),contact]
    rfl

def askCode (d : Bool) (q : Nat) :=
  (Machine.delay (fun _ => !d) 1).comp
    ((rewind (fun t => stock t (-1) ^^ d) (fun t => stock t 0) (start q)).comp armCode)

theorem ask_ok (d : Bool) (q : Nat) (w : Tape) : (askCode d q).run w=ask d q w := by
  have r := realize (signals d q (arm w)) (arm w) (start q) (fun i => by rw [signals])
  rw [show signals d q (arm w) 1=(fun t => stock t (-1) ^^ d) by rw [signals],
      show signals d q (arm w) 0=(fun t => stock t 0) by rw [signals]] at r
  rw [askCode,Machine.combine,Machine.combine,arm_ok,r]
  funext i
  rw [Machine.delay_ok]
  cases i with
  | zero => rfl
  | succ i =>
    rw [if_neg (by omega),ask]
    rfl

end Rule30.Rotor.Front.Pair.Compass.Port.Driver
