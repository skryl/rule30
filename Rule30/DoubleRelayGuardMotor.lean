import Rule30.DoubleRelayGuardTile
import Rule30.DoubleRelayGuardBatch
import Rule30.TwoFiveGuardedPeriodic

/-!
A repeating guarded operation. The high bit written into a signed
digit drives a whole binary bank. Its outgoing borrow goes through
the five-state receiver and a packet map back to a guarded input.
The preparation of the western half-line uses neither input bit.
-/
namespace Rule30.Two.Feedback.Five.OutPort
open Control Recurrent Packet Routing.Op

def positive (s : State) := decide (s=4)
def repeatPort (y : Row) := Dense.load Receiver.codes (Dense.load (drive positive).tape (shield y))
def bank (k : Nat) (y : Row) := tape (binary 0 k) (repeatPort y)
def source (k : Nat) (y : Row) := load 2 (bank k y)
def loop (k : Nat) (v : Row) := gate (frame (front v k) 5)

def Paid (k : Nat) (v : Row) : Prop :=
  let x := front v k
  opening v k=0 ∧ closing v k+(v 0).toNat=2^k*(v 0).toNat ∧
    x 0=v 0 ∧ x 1=true ∧ Has (frame x 5) 0 8 (packet (Receiver.result (v 0))) ∧
    Has (frame x 15) 0 8 (packet (encode (v 0)))

def Round (k : Nat) (x : Row) : Prop :=
  opened x=2 ∧ digit (close x)=2-(x 0).toNat ∧
    close x 4=(!x 0) ∧ step x 0=close x 4 ∧ Paid k (step x)

variable {x y v : Row} {k n : Nat}

theorem tapePins (ds : List Digit) (a : Pins x n y) :
    Pins (tape ds x) (22*ds.length+n) (tape ds y) := by
  induction ds with
  | nil => simp [tape,a]
  | cons d ds ih =>
    rw [tape,tape,List.length_cons,show 22*(ds.length+1)+n=22+(22*ds.length+n) by omega]
    exact loadPins _ ih

theorem portPins (a : Pins x n y) : Pins (repeatPort x) (285+n) (repeatPort y) := by
  have g := Dense.pins Receiver.safe (Dense.pins (drive positive).safe (shieldPins a))
  have l : (drive positive).tape.length=10 := Device.cost_map _
  rw [l,show Receiver.codes.length=5 by rfl,show 19*5+(19*10+n)=285+n by omega] at g
  exact g

theorem sourcePins (k : Nat) (a : Pins x n y) :
    Pins (source k x) (307+22*k+n) (source k y) := by
  have g := loadPins 2 (tapePins (binary 0 k) (portPins a))
  rw [length,show 22+(22*k+(285+n))=307+22*k+n by omega] at g
  exact g

theorem pay (v : Row) (p : LeftEq v (bank k y)) (g : v 1=true) :
    Paid k v ∧ LeftEq (loop k v) y ∧ loop k v 0=v 0 ∧ loop k v 1=true := by
  have a : Armed v (binary 0 k) (repeatPort y) := ⟨p,g⟩
  obtain ⟨o,b,c⟩ := subtract a (Nat.pow_pos (by decide))
  have f := a.finish
  rw [length] at f
  rw [decide_eq_true rfl,Bool.and_true] at b
  rw [b,Nat.zero_add] at c
  have h := Receiver.jump (y:=Dense.load (drive positive).tape (shield y)) f.1
  rw [b] at h
  have s : positive (Receiver.result (v 0))=v 0 := by cases v 0 <;> rfl
  have t := transmit (target:=y) (f:=positive) h
  rw [s] at t
  have u := (drive positive).run h
  have l : (drive positive).tape.length=10 := Device.cost_map _
  rw [l,← frame_add,drive,Device.apply_map,s] at u
  exact ⟨⟨o,c,b,f.2,h.data,u.data⟩,t⟩

theorem routed (a : LeftEq x (source k y)) (g : x 1=true) :
    Round k x ∧ LeftEq (loop k (step x)) y ∧ loop k (step x) 0=(!x 0) ∧ loop k (step x) 1=true := by
  have r : Armed x ((2:Digit)::binary 0 k) (repeatPort y) := ⟨a,g⟩
  obtain ⟨p,b⟩ := r.next
  obtain ⟨o,m,w⟩ := r.read
  have s : sign 2 (x 0)=(!x 0) := by cases x 0 <;> rfl
  have t : minus 2 (x 0)=2-(x 0).toNat := by cases x 0 <;> rfl
  obtain ⟨i,l,j,h⟩ := pay _ (k:=k) p.base p.guard
  exact ⟨⟨o,m.trans t,w.high.trans s,b.trans w.high.symm,i⟩,l,j.trans (b.trans s),h⟩

theorem edited (a : LeftEq x (source k y)) (g : x 1=true) :
    Paid k (changed x) ∧ changed x 0=x 0 ∧ LeftEq (loop k (changed x)) y ∧
      loop k (changed x) 0=x 0 ∧ loop k (changed x) 1=true := by
  have r : Armed x ((2:Digit)::binary 0 k) (repeatPort y) := ⟨a,g⟩
  obtain ⟨p,b⟩ := r.force
  have e : changed x 0=x 0 := by
    rw [b,r.next.2];cases x 0 <;> rfl
  obtain ⟨i,l,j,h⟩ := pay _ (k:=k) p.base p.guard
  exact ⟨i,e,l,j.trans e,h⟩

theorem endTime (x : Row) : Guarded.after x 197 285=gate (frame x 5) := by
  funext i
  unfold Guarded.after Rotor.Front.shift Ruler.frame gate
  rw [← frame_add]
  unfold frame Ruler.frame
  rw [translate,← run_add]
  congr 1 <;> omega

theorem alignedLoop (k : Nat) (v : Row) :
    Guarded.after v (197+13*k) (285+22*k)=loop k v := by
  have g : Guarded.after v (13*k) (22*k)=front v k := by
    funext i
    unfold Guarded.after Rotor.Front.shift Ruler.frame front
    congr 1;omega
  rw [Nat.add_comm 197,Nat.add_comm 285,← Guarded.after_after,g,endTime];rfl

theorem alignedRound (k : Nat) (x : Row) :
    Guarded.after x (210+13*k) (307+22*k)=loop k (step x) := by
  rw [show 210+13*k=13+(197+13*k) by omega,show 307+22*k=22+(285+22*k) by omega,
    ← Guarded.after_after,afterStep,alignedLoop]

def motor (k : Nat) : Guarded.Tile where
  ticks := 210+13*k
  cells := 307+22*k
  pos := by omega
  act q := !q
  make := source k
  Observed := Round k
  preserve := sourcePins k
  send := by
    intro x y a g
    have h := routed a g
    rw [← alignedRound] at h
    exact h

end Rule30.Two.Feedback.Five.OutPort
