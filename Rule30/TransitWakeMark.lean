import Rule30.TransitWakeEdit

/-!
A second source of permanent writable bits. At a zero of the
period-28 carrier, complement the next bit. This mark survives, and
the same periodic-prefix argument gives a protected register with
a four-tick launch clock. The carrier also permits finite programs
to be assembled without changing the background.
-/
namespace Rule30.Transit.Wake
open Carrier (ray background Agree)

structure Mark (x : Row) (s : Nat) : Prop where
  left : Agree 0 x (ray background s)
  bit : x 1≠ray background s 1

def seed (j : Int) := if j≤0 then background j else false

theorem seed.mark : Mark seed 0 := by
  constructor
  · rw [start];exact fun _ l => if_pos l
  rw [start];decide

variable {x : Row} {s p : Nat}

theorem Mark.after (h : Mark x s) (t : Nat) : Mark (ray x t) (s+t) := by
  have low (u : Nat) : Agree 0 (ray x u) (ray background (s+u)) := by
    rw [Carrier.add];exact h.left.after _
  refine ⟨low _,?_⟩
  induction t with
  | zero => rw [start,Nat.add_zero];exact h.bit
  | succ t ih =>
    rw [← Nat.add_assoc,Carrier.advance,Carrier.advance,
      low _ _ (show (1:Int)-2≤0 by decide),show (1:Int)-1=0 by decide,low _ _ (by decide),
      Carrier.zero]
    simpa [localRule] using ih

theorem cycle (s n : Nat) : ray background (s+4*n)=ray background s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.add_comm _ 4,Carrier.add,Carrier.cycle,ih]

theorem Mark.base (h : Mark x s) (dv : 4∣p) : Closed x p ((1:Int)-1) := by
  obtain ⟨n,rfl⟩ := dv
  have l := (h.after (4*n)).left
  rw [cycle] at l
  exact fun k u => (l _ (by omega)).trans (h.left _ (by omega)).symm

def span (p : Nat) := 28*bound p

theorem Mark.obstruction (h : Mark x s) (pos : 0<p) :
    ¬Closed x p (1+span p) := by
  intro r
  obtain ⟨i,j,l,u,e⟩ := Cascade.duplicate (bound p) (fun i => code x p (1+28*i))
    (fun _ => code.small ..)
  have f := (code.same e).before r (by unfold span;omega) (by unfold span;omega) (28*j)
  have g := (f 0 pos).1
  have k : (1:Int)+28*i-↑(28*j:Nat)≤0 := by omega
  rw [start,h.left _ k,Carrier.periodic s _ 1 (by omega),
    show (1:Int)+28*j-↑(28*j:Nat)=1 by omega] at g
  exact h.bit g.symm

def wait (p : Nat) := p*(span p+1)
def clock (i : Nat) := 4*2^i
def address (x : Row) (i : Nat) :=
  let p := clock i
  1+(Odometer.first (differences (ray x (wait p)) 1 p) (span p) : Int)

theorem clock.pos (i : Nat) : 0<clock i := Nat.mul_pos (by decide) (Nat.two_pow_pos i)

theorem clock.next (i : Nat) : clock (i+1)=clock i*2 := by
  rw [clock,clock,Nat.pow_succ,Nat.mul_assoc]

theorem Mark.ready (h : Mark x s) (i : Nat) :
    1≤address x i ∧ address x i≤1+span (clock i) ∧
      Rail (ray x (wait (clock i))) (clock i) (address x i) := by
  let u := clock i
  rcases progress (h.base (p:=u) (Nat.dvd_mul_right 4 _)) (clock.pos i) (span u+1) with
    c|⟨j,lo,hi,r⟩
  · exact False.elim ((h.after _).obstruction (clock.pos i) (c.lower (by unfold u at *;omega)))
  have eq : address x i=j := locate r lo (by unfold u at *;omega)
  rw [eq]
  exact ⟨lo,by unfold u at *;omega,r⟩

theorem Mark.late (h : Mark x s) (i t : Nat) (le : wait (clock i)≤t) :
    Rail (ray x t) (clock i) (address x i) := by
  have q := (h.ready i).2.2.later (t-wait (clock i))
  rwa [← Carrier.add,Nat.add_sub_cancel' le] at q

theorem Mark.next (h : Mark x s) (i : Nat) : address x i<address x (i+1) := by
  let t := max (wait (clock i)) (wait (clock (i+1)))
  have l := (h.late i t (Nat.le_max_left ..)).double
  have u := (h.late (i+1) t (Nat.le_max_right ..)).mismatch
  rw [clock.next] at u
  exact Int.lt_of_not_ge (fun q => u (l _ q))

theorem Mark.low (h : Mark x s) (i : Nat) : (i:Int)+1≤address x i := by
  induction i with
  | zero => simpa using (h.ready 0).1
  | succ i ih => have := h.next i;omega

end Rule30.Transit.Wake
