import Rule30.TransitPostGate

/-!
Two packet formats put a payload just beyond the erased marker, on
either parity of address. After the setup, the preceding blank stretch
allows the payload to reach any specified data bit. No cell farther
left sees the choice of payload before that write.
-/
namespace Rule30.Transit.Post
open Ruler (frame)
open West.Wait (Message)
open Arithmetic (Tape Agree)

def packet (n : Nat) (even b : Bool) (suffix : Row) : Row := fun j =>
  if j<13+2*n then marker j else
  if j=13+2*n then even || (!b) else
  if j=14+2*n then even || b else
  if j=15+2*n then b else
  if j=16+2*n then (!even) && b else suffix (j-(17+2*n))

def slot (even : Bool) : Int := if even then 16 else 15

def side (i : Nat) := decide (ray i%2=0)
def travel (i : Nat) := (16-ray i).toNat/2

variable {x y : Row} {n t i k : Nat} {b even : Bool} {j : Int}

theorem packet.same (n k : Nat) (a c b e : Bool) (x y : Row) (j : Int) (l : j<13+2*n) :
    load (packet n a b x) k j=load (packet n c e y) k j := by simp [load,packet,l]

theorem packet.ok (n : Nat) (le : 2≤n) (even b : Bool) (x : Row) :
    Message (packet n even b x) n (if even then false else b) := by
  have first : packet n even b x (13+2*n)=(even || (!b)) := by simp [packet]
  have next : packet n even b x (14+2*n)=(even || b) := by
    rw [packet,if_neg (by omega),if_neg (by omega),if_pos rfl]
  refine ⟨le,?_,fun j lo hi => ?_,?_,?_⟩
  · rw [packet,if_pos (by omega)];rfl
  · rw [packet,if_pos hi]
    simp [marker,show j≠14 by omega]
  · rw [first];cases even <;> rfl
  rw [first,next]
  cases even <;> cases b <;> rfl

theorem packet.suffix (n k : Nat) (even b : Bool) (x : Row) (t : Nat) :
    West.Supplies (frame (load (packet n even b x) k) t) (17+2*n) (frame x t) 0 := by
  apply West.Supplies.after
  intro i l
  rw [load,if_neg (by omega),packet,if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  congr 1
  omega

theorem packet.contact (le : 2≤n) (aligned : n%2=0) (k : Nat) (even b : Bool) (x : Row) :
    let z := load (packet n even b x) k
    (∀ t, t<n → frame z t 14=true) ∧
      (∀ j, 14≤j → j<slot even → frame z n j=false) ∧ frame z n (slot even)=b := by
  have h := loaded (packet.ok n le even b x) k
  refine ⟨h.before,?_,?_⟩
  · intro j lo hi
    cases even with
    | false =>
      change j<15 at hi
      rw [show j=14 by omega]
      exact h.arrival.1
    | true =>
      change j<16 at hi
      rcases show j=14 ∨ j=15 by omega with rfl|rfl
      · exact h.arrival.1
      exact h.arrival.2
  cases even with
  | false => exact h.arrival.2
  | true =>
    let z := load (packet n true b x) k
    change frame z n 16=b
    have u : z (14+2*n)=true := by
      unfold z
      rw [load,if_neg (by omega),packet,if_neg (by omega),
        if_neg (by omega),if_pos rfl];rfl
    have v : z (15+2*n)=b := by
      unfold z
      rw [load,if_neg (by omega),packet,if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_pos rfl]
    have w : z (16+2*n)=false := by
      unfold z
      rw [load,if_neg (by omega),packet,if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_neg (by omega),if_pos rfl];rfl
    have p : Message z n false := h
    rw [alternative p aligned,u,v,w]
    simp

theorem travel.exact (i : Nat) : 0<travel i ∧ ray i+2*travel i=slot (side i) := by
  have := below i
  unfold travel slot side
  split <;> simp_all only [decide_eq_true_eq] <;> omega

theorem connect (pos : 0<t) (gap : ∀ u : Int, j<u → u<j+2*t → x u=false) :
    frame x t j=(x j ^^ x (j+2*t)) := by
  have q : Stream.Empty x (j+2*t+1) (t-1) := fun i l h => gap i (by omega) (by omega)
  have p := q.marker
  rw [Nat.sub_add_cancel pos,Int.add_sub_cancel,show j+2*t+1-↑(2*(t-1):Nat)-3=j by omega,
    Carrier.ray,show j+2*t-↑t=j+↑t by omega] at p
  exact p

theorem cleared (e : Agree i (idle n k) (fun _ => false)) (j : Int)
    (lo : ray i<j) (hi : j<14) : frame marker (k+n) j=false := by
  have u : Agree i (idle 0 (k+n)) (idle 0 0) := by
    intro a lt
    have z : idle 0 0 a=false := by rw [idle,Nat.zero_add,Ruler.origin];exact edge.2 _ (below a)
    exact (e a lt).trans z.symm
  have d := ((idle.digital 0).prefix_mod _ _ _).mp u
  rw [Nat.zero_mod] at d
  have q := rays.right i 0 ((k+n)/2^i) lo
  rw [Nat.one_mul,Nat.zero_add] at q
  have p : 2^i*((k+n)/2^i)=k+n := by
    have h := Nat.mod_add_div (k+n) (2^i)
    rw [d,Nat.zero_add] at h
    exact h
  rw [p,Ruler.origin] at q
  exact q.trans (edge.2 _ hi)

end Rule30.Transit.Post
