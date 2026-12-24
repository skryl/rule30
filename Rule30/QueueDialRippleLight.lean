import Rule30.QueueDialOrbitResult

/-! Keep the full comparison color, including the messages sent before
the command receiver opens. The same scout supplies this second
stream. Upon reaching the seed position the messages continue east
one site per tick to the receiver. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ripple
open Pulse (Word)
open Gong (release)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

abbrev Light := Option Nat
abbrev Stream := Nat → Light

def input (x : Row) (t : Nat) : Light := (Kite.east x 0 t 0).join

def east (x : Row) : Nat → Stream
  | 0,t => input x t
  | _+1,0 => none
  | d+1,t+1 => east x d t

theorem arrives (x : Row) (d t : Nat) : east x d (d+t)=input x t := by
  induction d with
  | zero => rw [Nat.zero_add];rfl
  | succ d ih => rw [Nat.succ_add,east,ih]

theorem dark (x : Row) (d t : Nat) (l : t<d) : east x d t=none := by
  induction d generalizing t with
  | zero => omega
  | succ d ih =>
    cases t with
    | zero => rfl
    | succ t => exact ih t (by omega)

theorem supplied (w : Word) (t : Nat) :
    east (Orbit.localRow (Orbit.code.row w) (body w)) (body w) (body w+t)=input root t := by
  rw [arrives,Orbit.centered]

theorem same (a : Nat) : Orbit.west (4*a)=Kite.scout (4*a) := by
  unfold Orbit.west Kite.scout;omega

def shade (a : Nat) := Kite.wire root a (2*(4*a+1))

theorem silent : shade 0=none := by
  rw [shade,show 2*(4*0+1)=2 from rfl,Kite.wire,if_neg (Orbit.base _),
    Kite.wire,if_neg (Orbit.base _),Kite.wire]

theorem light (a i k : Nat) (g : a=2^i*(2*k+1)) : shade a=some (i%3) := by
  have l : 2^i≤a := by
    rw [g];exact Nat.le_mul_of_pos_right _ (by omega)
  have e : Kite.age [] a=a := by simp [Kite.age,Kite.half,body]
  have f : Kite.lead [] a=2*a := by simp [Kite.lead,Beacon.delay]
  exact Kite.received [] a i k _ (e.trans g)
    (fun j h => Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) l)
    (by have := Kite.upper i;omega)

theorem present (a : Nat) (g : 0<a) : ∃c,shade a=some c := by
  obtain ⟨i,k,h⟩ := Ruler.decompose a g
  exact ⟨_,light a i k h⟩

theorem readout (a : Nat) : Kite.packet root 0 a=shade a := by
  rw [Kite.packet,Kite.lane,show (0+4*a-Kite.scout (4*a))/2=a by unfold Kite.scout;omega,
    Nat.zero_add];rfl

theorem arrival (t c : Nat) :
    input root t=some c ↔ ∃a,0<a ∧ t=6*a ∧ shade a=some c := by
  have y : input root t=some c ↔ Kite.east root 0 t 0=some (some c) := by
    unfold input
    cases Kite.east root 0 t 0 with
    | none => simp
    | some z => cases z <;> simp
  rw [y,Kite.atOrigin]
  constructor
  · rintro ⟨a,h,g⟩
    rw [readout] at g
    cases a with
    | zero => rw [silent] at g;contradiction
    | succ a => exact ⟨a+1,by omega,by unfold Kite.scout at h;omega,g⟩
  rintro ⟨a,_,rfl,h⟩
  exact ⟨a,by unfold Kite.scout;omega,by rw [readout,h]⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ripple
