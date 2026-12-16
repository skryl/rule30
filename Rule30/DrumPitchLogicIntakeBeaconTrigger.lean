import Rule30.DrumPitchLogicIntakeBeaconPrefix

/-! First arrival. Sufficiently far west the row agrees with its
39-tick, 18-site translate, while any packet with the marker must
disagree. The final two blocks are checked on a 16-site subword. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Beacon
open DrumMirror.Rail (shift shifted)
open Packet Plan.Packed
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

theorem clash : ∀d : Fin 3,0<d.val → ∀r : Fin 39,
    agree 16 (evolve three r.val >>> (114-18*d.val-r.val)) header=false := by
  decide +kernel

variable {x : Row} {odd b : Bool} {r d : Nat}

theorem near (h : Ready x odd b) (t : r<39) (l : 0<d) (u : d≤2) :
    ¬Mark (shift (run x r) (18*(d:Int))) 1 := by
  intro m
  have a := shorter m.1
  have c := (longer (h 3).tape).after (m:=171-2*r) r (by omega)
  have z := clash ⟨d,by omega⟩ l ⟨r,t⟩
  change agree 16 (evolve three r >>> (114-18*d-r)) header=false at z
  suffices agree 16 (evolve three r >>> (114-18*d-r)) header=true by
    rw [this] at z
    contradiction
  rw [agree,beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases e : i<16
  · have q := a i (by omega)
    rw [shift] at q
    rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,
      c _ (by omega),q,show (-171:Int)+↑r+↑(114-18*d-r+i:Nat) = -57+↑i-18*↑d by omega]
  simp [e]

theorem distant (h : Ready x odd b) (t : r<39) (l : 3≤d) :
    ¬Mark (shift (run x r) (18*(d:Int))) 1 := by
  intro m
  apply m.discrepancy
  have eq : run x r (14-18*(d:Int))=run (stepBy x 1) r (14-18*(d:Int)) := by
    apply light_cone
    intro j _ hi
    exact h.west _ (by omega)
  rw [shift,eq,place,place,shift,shifted,shifted,←run_add,←run_add]
  exact East.sameSite (by omega) (by omega)

theorem absent (h : Ready x odd b) (k t : Nat) (e : t<39*k) :
    ¬Mark (shift (run x t) (18*(k:Int))) 1 := by
  obtain ⟨p,u⟩ := h.later (t/39)
  have z : shift (run x t) (18*(k:Int))=
      shift (run (stepBy x (t/39)) (t%39)) (18*↑(k-t/39:Nat)) := by
    funext i
    rw [place,shift,shift,shifted,←run_add]
    exact East.sameSite (by omega) (by omega)
  rw [z]
  by_cases l : 3≤k-t/39
  · exact distant u (by omega) l
  exact near u (by omega) (by omega) (by omega)

def Fires (x : Row) (s : Int) (n t : Nat) := Mark (shift (run x t) (-s)) n
def First (x : Row) (s : Int) (n t : Nat) (b : Bool) :=
  Fires x s n t ∧ run x t (s+19)=b ∧ ∀r,r<t → ¬Fires x s n r

theorem arrival (h : Ready x false b) (k : Nat) :
    First x (-36*(k:Int)) 1 (78*k) b := by
  have a := h.even k 1
  rw [place,show 39*(2*k)=78*k by omega,show 18*↑(2*k:Nat)= -(-36*(k:Int)) by omega] at a
  refine ⟨a.mark,?_,?_⟩
  · have w := a.payload
    rwa [shift,show 19- -(-36*(k:Int))= -36*↑k+19 by omega] at w
  intro r hr
  rw [Fires,show -(-36*(k:Int))=18*↑(2*k:Nat) by omega]
  exact absent h (2*k) r (by omega)

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Beacon
