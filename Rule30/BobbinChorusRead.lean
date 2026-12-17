import Rule30.BobbinChorusImpact

/-! Every raw target and both adjacent controls are literal cells of the physical installation. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Chorus
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (pin due point physical)
open Echo (actual carrier site tick)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {w : Word} {i j k m n p r s t d : Nat}

def sensed (i k t : Nat) :=
  actual (delay i) t (wire i k t+1) || actual (delay i) t (wire i k t+2)

def context (i k : Nat) (q : Fin 256) (m : Nat) :=
  Parity.word (carrier (delay i)) (tick i+q.val) m (rank i k)

theorem literal (h : 14≤i) (k t : Nat) (j : Int) :
    frame (carrier (delay i)).x t ((carrier (delay i)).tap (rank i k)+j)=
      actual (delay i) t (wire i k t+j) := by
  rw [(reach (r:=rank i k) (by unfold rank;omega)).2]
  change frame (Crossing.load (delay i) true true) _ _=_
  rw [←physical,Crossing.view]
  change actual (delay i) t _=_
  congr 1
  unfold wire Echo.site depth point
  omega

theorem cell (h : 14≤i) (k : Nat) (q : Fin 256) (m : Nat) :
    Parity.digit (carrier (delay i)) (tick i+q.val) m (rank i k)=raw i k (visit i q m) := by
  have e := literal h k (visit i q m) 0
  rw [Int.add_zero,Int.add_zero] at e
  exact e

theorem control (h : 14≤i) (k : Nat) (q : Fin 256) (m : Nat) :
    Parity.control (carrier (delay i)) (tick i+q.val) m (rank i k)=sensed i k (visit i q m) := by
  rw [Parity.control,Parity.state,literal h,literal h]
  rfl

theorem status (i k t : Nat) :
    raw i k (t+1)=(raw i k t ^^ sensed i k t) := by
  unfold raw sensed Echo.actual
  rw [run,Rule30.step,show wire i k (t+1)=wire i k t+1 by
      unfold wire;rw [Echo.coordinates,Echo.coordinates];omega,
    Int.add_sub_cancel,show wire i k t+1+1=wire i k t+2 by omega]
  rfl

theorem gateAt (c : Clock) (p r m : Nat) :
    Parity.gate c p r (Parity.word c p m r) = Parity.control c p m r := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases l : m<2^r
    · exact (Parity.read c p r l).1
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
    rw [Nat.add_comm] at e
    rw [e,Parity.stable,Parity.copied]
    exact ih _ (by have := Nat.two_pow_pos r;omega)

theorem live {c : Fin 13} {q : Fin 256} (h : active c q i k) (l : m<43*2^span i) :
    let t := visit i q m
    tick i≤t ∧ t+1<tick (i+1) ∧ sensed i k t=table i k q (context i k q m) ∧
    raw i k (t+1)=(raw i k t ^^ sensed i k t) ∧ Effective c i k t ∧ Effective c i k (t+1) := by
  have u := (during h.1).2.2.1
  obtain ⟨a,b⟩ := deadline h.1.2.2.2 q l
  refine ⟨a,b,?_,status _ _ _,impact h (by omega),impact h (by omega)⟩
  rw [table,context,gateAt,control h.1.1]

end Rule30.ForwardLoom.Bobbin.Fifo.Chorus
