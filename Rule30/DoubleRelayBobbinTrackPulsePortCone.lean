import Rule30.DoubleRelayBobbinTrackPulsePortGate
import Rule30.Packet

/-! Short forward cones beside the renewable western oscillator. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulsePort
open ForwardLoom.B75.Pulse Packet Plan.Packed
set_option Elab.async false

variable {x : Row} {b : Bool} {k n v : Nat}

theorem time (h : Ready x) (t : Nat) : run x t 0=clock t := by
  have z := ((h.laps (t/8)).through (t%8) (by omega)).1 0
  rw [←run_add,Nat.div_add_mod,head] at z
  simpa [clock] using z

theorem gate.time (h : gate x b) (t : Nat) : run x t 0=clock (3+t) := by
  by_cases l : t≤5
  · have z := (h.through t l).1 0
    simpa [head] using z
  have z := PulsePort.time h.reset (t-5)
  rw [←run_add,show 5+(t-5)=t by omega] at z
  rw [z,clock,clock,show (t-5)%8=(3+t)%8 by omega]

def roll (k v : Nat) : Nat → Nat
  | 0 => v
  | i+1 => update 1 (join 1 1 (clock (k+i)).toNat (roll k v i))

theorem active (w : Has x 1 n v) (h : ∀i,run x i 0=clock (k+i))
    (t : Nat) (l : t≤n) : Has (run x t) 1 (n-t) (roll k v t) := by
  induction t with
  | zero => exact w
  | succ t ih =>
    have a : Has (run x t) 0 1 (clock (k+t)).toNat := by
      intro j e
      rw [show j=0 by omega,Int.natCast_zero,Int.zero_add,h]
      cases clock (k+t) <;> rfl
    have z := a.append (ih (by omega))
    rw [roll]
    exact z.after 1 (by omega)

def swap (v : Nat) (b : Bool) := if v.testBit 3=b then v else v ^^^ 8

theorem switch (w : Has x 1 n v) (c : Bool) : Has (set x c) 1 n (swap v c) := by
  intro i l
  have z : (8:Nat).testBit i=decide (i=3) := by
    rw [show (8:Nat)=2^3 by rfl,Nat.testBit_two_pow]
    simp [eq_comm]
  by_cases d : i=3
  · subst i
    rw [show 1+↑(3:Nat)=(4:Int) by decide,set,if_pos rfl,swap]
    split
    · assumption
    · rename_i e
      rw [Nat.testBit_xor,z]
      cases a : v.testBit 3 <;> cases c <;> simp_all
  · rw [single _ _ _ (by omega),swap]
    split
    · exact w i l
    · rw [Nat.testBit_xor,z,decide_eq_false d]
      simpa using w i l

def digit (v : Nat) := bits (v.testBit 0) (v.testBit 1)
  (v.testBit 2) (v.testBit 3) (v.testBit 4)

theorem sample (w : Has x 1 n v) (l : 5≤n) : packet x=digit v := by
  unfold digit
  rw [w 0 (by omega),w 1 (by omega),w 2 (by omega),w 3 (by omega),w 4 (by omega)]
  rfl

theorem short (w : Has x 1 n v) (h : gate x b) (i : Nat) (l : 8*i+10≤n) :
    packet (run x (8*i+5))=digit (roll 3 v (8*i+5)) :=
  sample (active w h.time _ (by omega)) (by omega)

end Rule30.DoubleRelay.Bobbin.Track.PulsePort
