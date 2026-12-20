import Rule30.LampStopCarrier29IndexStrobe

/-! A finite loader with independent literal address and data fields, fixed exteriors, and no address computation. -/
namespace Rule30.LampStop.Carrier29.Index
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

def ten : List Bool → List Bool
  | [] => []
  | b::w => List.replicate 10 b ++ ten w

theorem size (w : List Bool) :
    (ten w).length=10*w.length ∧ (ten w).count true=10*w.count true := by
  induction w with
  | nil => simp [ten]
  | cons b w ih =>
    rw [ten,List.length_append,List.count_append,List.length_replicate,List.count_replicate,
      ih.1,ih.2,List.length_cons]
    cases b <;> simp [List.count_cons] <;> omega

def data : List Bool → Nat → Nat → Bool
  | [],_,_ => false
  | d::v,p,j => if j<1008 then (plate d p).testBit j else data v (p+7) (j-1008)

def load (x : Row) (n p : Nat) (v : List Bool) : Row := fun j =>
  if j≤-↑n then data v p (-j-↑n).toNat else x j

def board (w v : List Bool) : Row :=
  load (Carrier29.board true (ten w)) (port (ten w)) (offset (ten w)) v

def entry (w : List Bool) := 2+7150*w.length
def start (w : List Bool) := 6+4880*w.length
def phase (w : List Bool) := 23+50*w.length

variable {x : Row} {n p : Nat} {u v : List Bool}

theorem east (x : Row) (n p : Nat) (v : List Bool) {j : Int} (l : (1:Int)-↑n≤j) :
    load x n p v j=x j := if_neg (by omega)

theorem placed (f : ∀j : Nat,x (-↑(n+j:Nat))=data v p j) : Fields x n p v := by
  induction v generalizing n p with
  | nil => trivial
  | cons b v ih =>
    refine ⟨fun j l => by rw [f,data,if_pos l],ih ?_⟩
    intro j
    rw [show n+1008+j=n+(1008+j) by omega,f,data,if_neg (by omega),
      show 1008+j-1008=j by omega]

theorem deck (x : Row) (n p : Nat) (v : List Bool) :
    Fields (load x n p v) n p v := by
  apply placed
  intro j
  rw [load,if_pos (by omega),show (-(-↑(n+j:Nat))-↑n:Int).toNat=j by omega]

theorem west (x : Row) (n p : Nat) (v : List Bool) {j : Int}
    (l : j≤-↑(n+1008*v.length:Nat)) : load x n p v j=false := by
  have z (r : Nat) (h : 1008*v.length≤r) : data v p r=false := by
    clear l
    induction v generalizing r p with
    | nil => rfl
    | cons b v ih =>
      rw [List.length_cons] at h
      rw [data,if_neg (by omega)]
      exact ih _ _ (by omega)
  rw [load,if_pos (by omega),z _ (by omega)]

theorem independent (u : List Bool) (s : Fields x n p (u++b::v)) :
    x (-↑(n+1008*u.length+59:Nat))=(word b (p+7*u.length)).testBit 59 := by
  induction u generalizing n p with
  | nil =>
    rw [List.length_nil,Nat.mul_zero,Nat.add_zero]
    exact (s.1 _ (by decide)).trans (same_start b p 59 (by decide))
  | cons a u ih =>
    rw [List.cons_append] at s
    rw [List.length_cons,show n+1008*(u.length+1)=n+1008+1008*u.length by omega,
      show p+7*(u.length+1)=p+7+7*u.length by omega]
    exact ih s.2

theorem initial (w v : List Bool) :
    Arrival (board w v) (entry w) (phase w) (start w+290*w.count true) ∧
    Fields (board w v) (entry w) (phase w) v := by
  have h := (visit (ten w) []).1
  rw [List.append_nil] at h
  have d := deck (Carrier29.board true (ten w)) (port (ten w)) (offset (ten w)) v
  have z : Arrival (board w v) (port (ten w)) (offset (ten w)) (date (ten w)) :=
    Meter.same h (fun _ l => east _ _ _ _ l)
  rw [show port (ten w)=entry w by unfold port entry;rw [(size w).1];omega,
    show offset (ten w)=phase w by unfold offset phase;rw [(size w).1];omega] at z
  rw [show date (ten w)=start w+290*w.count true by
       unfold date cost start;rw [(size w).1,(size w).2];omega] at z
  change Fields (board w v) (port (ten w)) (offset (ten w)) v at d
  rw [show port (ten w)=entry w by unfold port entry;rw [(size w).1];omega,
    show offset (ten w)=phase w by unfold offset phase;rw [(size w).1];omega] at d
  exact ⟨z,d⟩

end Rule30.LampStop.Carrier29.Index
