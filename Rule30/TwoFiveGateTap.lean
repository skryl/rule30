import Rule30.TwoFiveGates
import Rule30.TwoFivePartitions
import Rule30.TwoFiveMeterTap

/-!
Take any legal three-site question about the right subsystem of a
stationary 11-tick clock. A left tape independent of all the data
delivers the answer, on the same trajectory, to a five-state device.
At n=0 the question is about three ordinary unencoded input cells.
-/
namespace Rule30.Two.Feedback.Five.Classes
open Packet Routing.Op Recurrent Plan.Packed
open Meter (Same attach)

def front (r : Row) : Triple := ⟨pack (fun i => r (0+i)) 3,pack_lt _ _⟩

theorem has_front {x r : Row} (h : Same x r) : Has x 0 3 (front r).val := by
  intro i hi
  rw [front,pack_bit,decide_eq_true hi,Bool.true_and]
  exact (h _ (by omega)).symm

def input (r : Row) (n : Nat) := front (run (attach Meter.profile r) (11*n))

theorem input_zero (r : Row) : input r 0=front r := by
  apply Fin.ext
  change pack (fun i => attach Meter.profile r (0+i)) 3=pack (fun i => r (0+i)) 3
  congr 1

def time (n : Nat) (g : Gate) := 11*n+(op g).ticks
def origin (n : Nat) (g : Gate) : Int :=
  Receiver.site (time n g)-↑(op g).ticks+↑(op g).width

def core (n : Nat) (g : Gate) (d : Device) (r : Row) :=
  attach (Meter.load n ((op g).load (Receiver.arm (time n g) d))) r

def seed (n : Nat) (g : Gate) (d : Device) (r : Row) : Row :=
  fun i => core n g d r (i-origin n g)

def board (n : Nat) (g : Gate) (d : Device) (r : Row) :=
  Receiver.board (time n g) d (seed n g d r)

theorem contact (n : Nat) (g : Gate) (d : Device) (r : Row) :
    Receiver.Ready (run (seed n g d r) (time n g)) (time n g) d ∧
    run (seed n g d r) (time n g) (Receiver.site (time n g))=action g (input r n) := by
  have a : LeftEq (core n g d r) (Meter.load n ((op g).load (Receiver.arm (time n g) d))) :=
    fun _ h => if_pos h
  have e : Same (core n g d r) r := fun _ h => if_neg (by omega)
  obtain ⟨p,q⟩ := Meter.through a e
  have s := Meter.initial (x:=attach Meter.profile r) (r:=r) (fun _ h => if_pos h)
    (fun _ h => if_neg (by omega)) n
  have k : Same (run (core n g d r) (11*n)) (run (attach Meter.profile r) (11*n)) :=
    fun i hi => (q i hi).trans (s.2 i hi).symm
  have b := fire p (has_front k)
  have y : Receiver.focus (time n g) (run (seed n g d r) (time n g))=
      (op g).turn (run (core n g d r) (11*n)) := by
    funext i
    unfold Receiver.focus seed
    rw [translate,Routing.Op.turn,← run_add]
    congr 1
    unfold origin
    omega
  refine ⟨show LeftEq _ _ by rw [y];exact b.1,?_⟩
  have z := (congrFun y 0).trans b.2
  rwa [Receiver.focus,Int.zero_add] at z

theorem pulse (n : Nat) (g : Gate) (d : Device) (r : Row) (u : Nat) :
    detector.fires (run (board n g d r) u) ↔
      u=Receiver.date (time n g) d ∧ d.action (Receiver.result (action g (input r n)))=0 := by
  rw [board,Receiver.pulse (contact n g d r).1,(contact n g d r).2]

theorem edited (n : Nat) (g : Gate) (d : Device) (r : Row) (u : Nat) :
    let z := toggle (run (seed n g d r) (time n g)) (Receiver.site (time n g))
    detector.fires (run (Receiver.board (time n g) d z) u) ↔
      time n g+u=Receiver.date (time n g) d ∧
      d.action (Receiver.result (!(action g (input r n))))=0 := by
  have h := Receiver.edited (contact n g d r).1 u
  rw [(contact n g d r).2] at h
  exact h

/-- All 24 raw gates use the same number of turns. -/
theorem short (g : Gate) : Receiver.rounds (time 0 g)=6 := by
  have t := limits g
  unfold Receiver.rounds Receiver.chunks time
  omega

theorem realize {f : Triple → Bool} (a : Robust f) :
    ∃ g : Gate, ∀ (r : Row) (u : Nat),
      detector.fires (run (board 0 g Device.skip r) u) ↔
      u=Handoff.date 6 Device.skip ∧ f (front r)=true := by
  have k : Legal (fun i => !(f i)) := by
    obtain ⟨b,c,d,e⟩ := necessary a
    unfold Legal
    refine ⟨congrArg Bool.not b,congrArg Bool.not c,congrArg Bool.not d,?_⟩
    rcases e with e|e <;> simp [e]
  obtain ⟨g,h⟩ := choose k
  refine ⟨g,fun r u => ?_⟩
  rw [pulse,h,input_zero,Receiver.date,short]
  exact and_congr Iff.rfl (by dsimp only;cases f (front r) <;> decide)

/-- The catalogue and the same stationary detector suffice for every
    robust Boolean response. The alarm has one common date. -/
theorem exact_alarm (f : Triple → Bool) :
    Robust f ↔ ∃ g : Gate, ∀ (r : Row) (u : Nat),
      detector.fires (run (board 0 g Device.skip r) u) ↔
      u=Handoff.date 6 Device.skip ∧ f (front r)=true := by
  refine ⟨realize,fun h => ?_⟩
  obtain ⟨g,h⟩ := h
  have e : f=fun u => !(action g u) := by
    funext u
    let r : Row := fun i => u.val.testBit i.toNat
    have a : front r=u := by
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro i
      rw [front,pack_bit]
      by_cases hi : i<3
      · simp [r,hi]
      have z := Nat.testBit_mod_two_pow u.val 3 i
      rw [Nat.mod_eq_of_lt (show u.val<2^3 from u.isLt),decide_eq_false hi,Bool.false_and] at z
      rw [decide_eq_false hi,Bool.false_and,z]
    have b := h r (Handoff.date 6 Device.skip)
    rw [pulse,input_zero,a,Receiver.date,short,and_iff_right rfl,and_iff_right rfl] at b
    cases w : action g u <;> cases k : f u <;> rw [w,k] at b <;> first | rfl | contradiction | revert b;decide
  rw [e]
  obtain ⟨l,o,h⟩ := robust g
  exact ⟨l,fun y => !(o y),fun x u a b => congrArg Bool.not (h x u a b)⟩

end Rule30.Two.Feedback.Five.Classes
