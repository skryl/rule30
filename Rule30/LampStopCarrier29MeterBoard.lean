import Rule30.LampStopCarrier29MeterPad

/-! A fixed western seed and an independently writable target immediately beyond a selected tap. -/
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

theorem separation (i : Nat) : 3+i≤tap i := by
  induction i with
  | zero =>
    have a : tap 0=3 := by decide +kernel
    omega
  | succ i ih =>
    have f : tap i<tap (i+1) := meter.grows i
    omega

theorem pattern (j : Nat) : turn 2 seed j=decide (j=0 ∨ j=3 ∨ j=4) := by
  by_cases a : j<5
  · exact (show ∀j : Fin 5, turn 2 seed j.val=decide (j.val=0 ∨ j.val=3 ∨ j.val=4)
      by decide +kernel) ⟨j,a⟩
  rw [(moving 2).2 _ (by omega),decide_eq_false (by omega)]

def stored (i : Nat) (b : Bool) (j : Nat) :=
  if j=tap i+1 then b else turn 2 seed j

def mount (x : Row) (n i : Nat) (b : Bool) : Row := fun j =>
  if j≤-↑n then stored i b (-j-↑n).toNat else x j

def load (v : List Bool) (i : Nat) (b : Bool) :=
  mount (board true (pad i v)) (port (pad i v)) i b

def target (v : List Bool) (i : Nat) : Int :=
  -↑(port (pad i v)+tap i+1:Nat)

variable {x y : Row} {n p t i : Nat} {b : Bool} {v : List Bool}

theorem field (x : Row) (n i : Nat) (b : Bool) :
    strip (mount x n i b) n=stored i b := by
  funext j
  rw [strip,mount,if_pos (by omega),show (-(-↑(n+j:Nat))-↑n:Int).toNat=j by omega]

theorem installed (v : List Bool) (i : Nat) (b : Bool) :
    Agree (tap i+1) (strip (load v i b) (port (pad i v))) (turn 2 seed) := by
  rw [load,field]
  intro j l
  exact if_neg (by omega)

theorem exterior (l : j<target v i) : load v i b j=false := by
  have a := separation i
  unfold target at l
  rw [load,mount,if_pos (by omega),stored,if_neg (by omega),pattern,decide_eq_false (by omega)]

theorem unaltered (l : (1:Int)-↑(port (pad i v))≤j) :
    load v i b j=board true (pad i v) j := if_neg (by omega)

theorem distinct (v : List Bool) (i : Nat) :
    load v i false (target v i)=false ∧ load v i true (target v i)=true ∧
    ∀j,j≠target v i → load v i false j=load v i true j := by
  have a (b : Bool) : load v i b (target v i)=b := by
    unfold load target mount
    rw [if_pos (by omega),stored,if_pos (by omega)]
  refine ⟨a _,a _,?_⟩
  intro j h
  unfold target at h
  unfold load mount
  split
  · rw [stored,stored,if_neg (by omega),if_neg (by omega)]
  rfl

theorem independent (v : List Bool) (i t : Nat) :
    Rightmost (frame (load v i false) t) (frame (load v i true) t) (target v i) := by
  apply Ruler.front
  obtain ⟨a,b,c⟩ := distinct v i
  exact ⟨by rw [a,b]; decide,fun j l => c j (by omega)⟩

theorem same (h : Arrival x n p t) (e : ∀j≥(1:Int)-↑n,y j=x j) : Arrival y n p t := by
  have eq (r : Nat) : trit y n r=trit x n r := by
    rw [Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,
      Ruler.same e r _ (by omega),Ruler.same e r _ (by omega)]
  refine ⟨h.aligned,fun r l => (eq r).trans (h.prior r l),?_⟩
  intro r l
  have a := h.active r l
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add] at a ⊢
  rw [Ruler.same e _ _ (by omega),Ruler.same e _ _ (by omega)]
  exact a

theorem trigger (v : List Bool) (i : Nat) (b : Bool) :
    Arrival (load v i b) (port (pad i v)) (offset (pad i v)) (date (pad i v)) := by
  have a := (visit (pad i v) []).1
  rw [List.append_nil] at a
  exact same a (fun _ l => unaltered l)

end Rule30.LampStop.Carrier29.Meter
