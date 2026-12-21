import Rule30.BobbinLogicTailPrimeEpochForkBoard

/-!
Both settings retain an unbounded register hierarchy on one orbit.
The carrier period is now three. The finite search and first-return
arguments use the general Wake estimates with a period-36 spacing.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


open Rule30.Transit Rule30.Transit.Wake
namespace Registers
structure Seed (x : Row) (s : Nat) : Prop where
  left : Agree 0 x (ray stock s)
  bit : x 1≠ray stock s 1

variable {x : Row} {s p : Nat}

theorem Seed.after (h : Seed x s) (t : Nat) : Seed (ray x t) (s+t) := by
  have low (u : Nat) : Agree 0 (ray x u) (ray stock (s+u)) := by
    rw [Carrier.add];exact h.left.after _
  refine ⟨low _,?_⟩
  induction t with
  | zero => rw [start,Nat.add_zero];exact h.bit
  | succ t ih =>
    rw [← Nat.add_assoc,Carrier.advance,Carrier.advance,
      low _ _ (show (1:Int)-2≤0 by decide),show (1:Int)-1=0 by decide,low _ _ (by decide),
      EpochFork.low]
    simpa [localRule] using ih

theorem Seed.base (h : Seed x s) (dv : 3∣p) : Closed x p ((1:Int)-1) := by
  obtain ⟨n,rfl⟩ := dv
  have l := (h.after (3*n)).left
  rw [period] at l
  exact fun k u => (l _ (by omega)).trans (h.left _ (by omega)).symm

def extent (p : Nat) := 36*bound p

theorem Seed.obstruction (h : Seed x s) (pos : 0<p) :
    ¬Closed x p (1+extent p) := by
  intro r
  obtain ⟨i,j,l,u,e⟩ := Cascade.duplicate (bound p) (fun i => code x p (1+36*i))
    (fun _ => code.small ..)
  have f := (code.same e).before r (by unfold extent;omega) (by unfold extent;omega) (36*j)
  have g := (f 0 pos).1
  have k : (1:Int)+36*i-↑(36*j:Nat)≤0 := by omega
  rw [start,h.left _ k,EpochFork.same s _ 1 (by omega),
    show (1:Int)+36*j-↑(36*j:Nat)=1 by omega] at g
  exact h.bit g.symm

def delay (p : Nat) := p*(extent p+1)
def rate (i : Nat) := 3*2^i
def slot (x : Row) (i : Nat) :=
  let p := rate i
  1+(Odometer.first (differences (ray x (delay p)) 1 p) (extent p) : Int)

theorem rate.pos (i : Nat) : 0<rate i := Nat.mul_pos (by decide) (Nat.two_pow_pos i)

theorem rate.next (i : Nat) : rate (i+1)=rate i*2 := by
  rw [rate,rate,Nat.pow_succ,Nat.mul_assoc]

theorem Seed.ready (h : Seed x s) (i : Nat) :
    1≤slot x i ∧ slot x i≤1+extent (rate i) ∧
      Rail (ray x (delay (rate i))) (rate i) (slot x i) := by
  let u := rate i
  rcases progress (h.base (p:=u) (Nat.dvd_mul_right 3 _)) (rate.pos i) (extent u+1) with
    c|⟨j,lo,hi,r⟩
  · exact False.elim ((h.after _).obstruction (rate.pos i) (c.lower (by unfold u at *;omega)))
  have eq : slot x i=j := locate r lo (by unfold u at *;omega)
  rw [eq]
  exact ⟨lo,by unfold u at *;omega,r⟩

theorem Seed.late (h : Seed x s) (i t : Nat) (le : delay (rate i)≤t) :
    Rail (ray x t) (rate i) (slot x i) := by
  have q := (h.ready i).2.2.later (t-delay (rate i))
  rwa [← Carrier.add,Nat.add_sub_cancel' le] at q

theorem Seed.next (h : Seed x s) (i : Nat) : slot x i<slot x (i+1) := by
  let t := max (delay (rate i)) (delay (rate (i+1)))
  have l := (h.late i t (Nat.le_max_left ..)).double
  have u := (h.late (i+1) t (Nat.le_max_right ..)).mismatch
  rw [rate.next] at u
  exact Int.lt_of_not_ge (fun q => u (l _ q))

theorem Seed.low (h : Seed x s) (i : Nat) : (i:Int)+1≤slot x i := by
  induction i with
  | zero => simpa using (h.ready 0).1
  | succ i ih => have := h.next i;omega

theorem Seed.index (h : Seed x s) (g : Rail (ray x t) (rate i) j) : j=slot x i := by
  have a := g.later (delay (rate i))
  have b := (h.ready i).2.2.later t
  rw [← Carrier.add] at a b
  rw [Nat.add_comm] at a
  exact a.unique b

theorem Seed.lower {k : Nat} (h : Seed x s) (lt : k<i) : slot x k<slot x i := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases p : k=i
    · subst k;exact h.next i
    exact Int.lt_trans (ih (by omega)) (h.next _)


end Registers
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
