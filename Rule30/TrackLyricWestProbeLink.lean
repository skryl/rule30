import Rule30.TrackLyricWestProbeSpool

/-! The pilot carries its own phase. Two channels swap places after a
two- or three-tick wire, avoiding a static alternating background.
The incoming data, the two clocks and the three returning channels
share one record. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1500

def rider (j t : Nat) : Pair :=
  (reference j t,decide (j%2=1) && pilot j t)
def swap (base : Bool) (l : History Pair) : Pair :=
  if base then blank else (l.two.2,l.one.1)

theorem launch (j : Nat) : rider j 0=if j=0 then (true,false) else blank := by
  cases j with
  | zero => rfl
  | succ j =>
    have w : pilot (j+1) 0=false := Bool.eq_false_iff.mpr (by rw [Ne,transit];omega)
    simp [rider,reference,w,blank]

theorem flight (t j : Nat) :
    swap (decide (j=0)) (history blank (rider (j-1)) t)=rider j (t+1) := by
  cases j with
  | zero => simp [swap,rider,blank,reference,pilot]
  | succ j =>
    rw [swap,if_neg (by simp),Nat.add_sub_cancel,one,two]
    split <;> split <;>
      simp only [rider,reference,blank,Prod.mk.injEq] <;>
      constructor <;> apply Bool.eq_iff_iff.mpr <;>
      simp only [Bool.and_eq_true,decide_eq_true_eq,transit,Bool.false_eq_true,false_iff] <;> omega

structure Cell where
  msg : Packet
  pilot : Pair
  echo : Wire → Bool
  first : Motor
  second : Motor
  a : Color
  b : Color

def dark : Cell := ⟨none,blank,fun _ => false,idle,idle,0,0⟩
def empty : History Cell := ⟨dark,dark,dark⟩
def start : History Cell := ⟨{dark with pilot := (true,false)},dark,dark⟩

def ideal (f : Nat → Pair) (D j t : Nat) : Cell :=
  let x := port .anchor f D
  ⟨lane f D j t, rider j t, fun a => echo (localBit a f D) j t,
    rotor (finish f D) j t, rotor x j t,
    if j=0 then hold x (dial (finish f D)) t else 0,
    if j=0 then hold (port .occupied f D) (dial x) t else 0⟩
def stack (f : Nat → Pair) (D t j : Nat) : History Cell :=
  history dark (ideal f D j) t
def message (base : Bool) (incoming : Packet) (l : History Cell) :=
  if base then incoming else send l.now.msg l.one.msg
def reply (m : Packet) (g : Pair) (c r : History Cell) (a : Wire) :=
  sense a m c.now.msg g.1 || r.now.echo a
def tag : Packet → Bool
  | some x => x.last
  | none => false

variable (f : Nat → Pair) (D t j : Nat)

theorem openingEcho (a : Wire) : port a f D 0=false := rfl

theorem beginning : stack f D 0 j = if j=0 then start else empty := by
  have z : finish f D 0=false := rfl
  have q : ∀a,echo (localBit a f D) j 0=false := by
    intro a
    rw [echo,localBit,zero];rfl
  simp only [stack,history,ideal,initial _ z,initial _ (openingEcho f D _),zero,launch,q,
    hold,openingEcho]
  split <;> rfl

theorem currentCell : (stack f D t j).now=ideal f D j t := current ..

theorem transfer :
    message (decide (j=0)) (source f D (t+1)) (stack f D t (j-1))=lane f D j (t+1) := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [message,if_neg (by simp),lane,Nat.add_sub_cancel,currentCell,stack,one]
    split
    · rfl
    next h =>
      obtain rfl : t=0 := by omega
      change send (lane f D j 0) none=send (lane f D j 0) (lane f D j 0)
      rw [zero]

theorem pass :
    swap (decide (j=0)) (project Cell.pilot (stack f D t (j-1)))=rider j (t+1) := by
  rw [stack,image]
  exact flight t j

theorem bounce :
    reply (lane f D j (t+1)) (rider j (t+1)) (stack f D t j) (stack f D t (j+1))=
      fun a => echo (localBit a f D) j (t+1) := by
  funext a
  rw [reply,currentCell,currentCell,echo]
  rfl

theorem firstMotor : project Cell.first (stack f D t j)=spool (finish f D) j t := by
  rw [stack,image];rfl

theorem secondMotor : project Cell.second (stack f D t j)=spool (port .anchor f D) j t := by
  rw [stack,image];rfl

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid
