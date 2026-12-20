import Rule30.LampStopCarrier29MeterEdit

/-! The target bit survives the full clock history, including a single upstream carry intervention. -/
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

def Stores (x : Row) (n i t : Nat) (b : Bool) :=
  Agree (tap i+1) (strip x n) (turn t seed) ∧
  (strip x n (tap i+1) ^^ turn t seed (tap i+1))=(b ^^ turn 2 seed (tap i+1))

variable {x : Row} {n p t i k a r : Nat} {b : Bool} {u v : List Bool}

theorem starts (v : List Bool) (i : Nat) (b : Bool) :
    Stores (load v i b) (port (pad i v)) i 2 b := by
  refine ⟨installed v i b,?_⟩
  rw [load,field,stored,if_pos rfl]

theorem Stores.follows (s : Stores x n i a b) (h : Arrival x n p t) (e : p%29=a%29)
    (l : r≤t) : Stores (frame x r) n i (a+r) b := by
  refine ⟨track h e s.1 l,?_⟩
  induction r with
  | zero => rw [Ruler.origin,Nat.add_zero];exact s.2
  | succ r ih =>
    have m := (h.prior r l).trans (clock_congr (u:=a+r) (by omega))
    rw [step m,←Nat.add_assoc]
    exact (Arithmetic.control _ _ _ _ (track h e s.1 (by omega : r≤t))).trans (ih (by omega))

theorem block (i : Nat) (v : List Bool) :
    ∃q,2+date (pad i v)=29*(v.count true+2^(i+2)*q) := by
  obtain ⟨q,l⟩ := (lifted ((v.length+9)/29) i).2.2
  refine ⟨2*q,?_⟩
  have a : (pad i v).count true=v.count true := by simp [pad,List.count_replicate]
  rw [date,cost,length,a,slots,Nat.pow_succ,Nat.pow_succ,
    Nat.mul_assoc (2^i*2),Nat.mul_assoc (2^i),←Nat.mul_assoc 2 2 q,
    ←Nat.mul_assoc 2 (2*2) q,Nat.mul_left_comm (2^i) (2*(2*2)) q]
  omega

def value (i k : Nat) (b : Bool) :=
  (b ^^ turn 2 seed (tap i+1)) ^^ turn (29*k) seed (tap i+1)

theorem Stores.final (s : Stores x n i a b) (h : Arrival x n p t) (e : p%29=a%29)
    (d : ∃q,a+t=29*(k+2^(i+2)*q)) : frame x t (sink n i)=value i k b := by
  have f := (s.follows h e (Nat.le_refl _)).2
  obtain ⟨q,l⟩ := d
  have u : tap i<tap (i+1) := meter.grows i
  rw [l, periodic (i+1) k q _ (by omega)] at f
  rw [value,←f,strip]
  simp [sink,Bool.xor_assoc,Nat.add_assoc]

theorem payload (v : List Bool) (i : Nat) (b : Bool) :
    frame (load v i b) (date (pad i v)) (target v i)=value i (v.count true) b :=
  (starts v i b).final (trigger v i b) (aligned i v) (block i v)

theorem altered (u v : List Bool) (i : Nat) (b : Bool) :
    frame (edit u v i b) (remaining u v i) (target (u++false::v) i)=
      value i ((u++false::v).count true+1) b := by
  have h := trigger (u++false::v) i b
  have g := reaches u v i b
  have d := arrival u v i
  have a := aligned i (u++false::v)
  have l : date u+156≤date (pad i (u++false::v)) := by
    unfold remaining at d
    omega
  have r : Stores (edit u v i b) (port (pad i (u++false::v))) i (2+(date u+156)) b := by
    have z : strip (edit u v i b) (port (pad i (u++false::v)))=
        strip (frame (load (u++false::v) i b) (date u+156)) (port (pad i (u++false::v))) := by
      have f := inside u v i
      funext j
      rw [strip,strip,(lowered u v i b).2.2,if_neg (by omega)]
    rw [Stores,z]
    exact (starts _ _ _).follows h a l
  apply r.final g
  · have := h.aligned
    have := g.aligned
    omega
  · obtain ⟨q,e⟩ := block i (u++false::v)
    exact ⟨q,by omega⟩

end Rule30.LampStop.Carrier29.Meter
