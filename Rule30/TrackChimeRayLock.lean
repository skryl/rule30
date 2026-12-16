import Rule30.TrackChimeRaySweep

/-! At the modified opening, the leading deviation is exactly on
the ray with the required period. Every next such ray lies west of
the previous one in moving coordinates. -/
namespace Rule30.TrackChime.Ray
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Short (Choices)
set_option Elab.async false
set_option maxHeartbeats 1500000

theorem digit (u : Word) (r : Nat) :
    (Cone.digit u+80*r+4)%2^(depth u.head?+1)=2^depth u.head? := by
  cases u with
  | nil =>
    change (72+80*r+4)%8=4
    omega
  | cons b v =>
    cases b <;> simp [depth,Cone.digit,body,Bool.toNat] <;> omega

def previous (p : CTS.Program) (w : Word) : Nat → Nat
  | 0 => 0
  | i+1 => delay p w i

variable (p : CTS.Program) (w : Word) (c : Choices) (i : Nat)

def launchAt := Cone.left p w (Cone.row p w) c i+4*Cone.half p w i
def sampleAt := Cone.right p w (Cone.row p w) c i

theorem earlier : previous p w i<delay p w i := by
  cases i with
  | zero =>
    have z := (bounds p w 0).1
    rw [previous];omega
  | succ i => exact rising p w i (Nat.lt_succ_self _)

theorem leading :
    Pulse.Signal (Cone.row p w) (launchAt p w c i) (track p w i) true := by
  let k := Cone.digit (line p w i)+80*c.one i+4
  let d := depth (line p w i).head?
  have v : ∃a,k=2^d*a ∧ a%2=1 := by
    have g := Nat.mod_add_div k (2^(d+1))
    have h : k%2^(d+1)=2^d := digit _ _
    rw [h,Nat.pow_succ,Nat.mul_assoc] at g
    refine ⟨1+2*(k/2^(d+1)),?_,by omega⟩
    rw [Nat.mul_add,Nat.mul_one]
    exact g.symm
  obtain ⟨a,z,b⟩ := v
  have f := Short.odd (Cone.clock p w) (Cone.rank i+d) a b
  rw [show (Cone.clock p w).x=Cone.row p w from rfl,
    show (Cone.clock p w).P=Cone.period p w from rfl,
    Nat.pow_add 2 (Cone.rank i),←Nat.mul_assoc,Nat.mul_assoc _ (2^d),←z] at f
  rw [launchAt,Cone.left,Cone.start,Cone.stamp _ _ (Cone.ready p w c i),
    Cone.epoch,Nat.mul_comm (80*c.one i),Nat.mul_comm 4,←Nat.mul_add,←Nat.mul_add]
  exact f

theorem timing :
    launchAt p w c i+delay p w i<sampleAt p w c i ∧
    sampleAt p w c i+4*Cone.half p w i<launchAt p w c (i+1) := by
  have a := Cone.travel p w (Cone.row p w) c i
  have b := Cone.before p w (Cone.row p w) c i (i+1) (by omega)
  have v := Cone.large p w i
  have z := (bounds p w i).2.1
  unfold Cone.report at b
  unfold launchAt sampleAt
  omega

theorem locked (n : Nat) (l : sampleAt p w c i≤n) :
    sweep (Cone.row p w) (launchAt p w c i)
      (arm (east (launchAt p w c i) (-1-↑(previous p w i))))
      (n-launchAt p w c i)=east n (track p w i) := by
  have b := earlier p w i
  have z := (bounds p w i).2.2
  have a := (timing p w c i).1
  rw [acquired (u:=delay p w i-previous p w i) (leading p w c i)
    (by omega) (by omega) (by omega),Nat.add_sub_of_le (by omega)]

end Rule30.TrackChime.Ray
