import Rule30.Cascade
import Rule30.PentaPulseCone

/-! A single causal cursor. The relative address, the internal
state and the entire row east of the western look radius may all
be used in the transition. Only the state ranges over a finite set.
The transition cannot also consult an absolute clock. -/
namespace Rule30.Penta.Pursuit
set_option Elab.async false

structure Cursor (x : Row) (N R : Nat) where
  ray : Nat → Int
  state : Nat → Fin N
  output : Nat → Bool
  causal : ∀s t,s≤t → ray t≤ray s
  update : ∀s t,ray s=ray t → state s=state t →
    (∀j,ray s-↑R≤j → Ruler.frame x s j=Ruler.frame x t j) →
    ray (s+1)=ray (t+1) ∧ state (s+1)=state (t+1) ∧ output s=output t

variable {x : Row} {N R a b t p : Nat} {l : Int}

namespace Cursor
variable (c : Cursor x N R)

def site (t : Nat) := c.ray t+↑t

theorem speed (t : Nat) : c.site (t+1)≤c.site t+1 := by
  have h := c.causal t (t+1) (by omega)
  unfold site
  omega

def Match (a b : Nat) := c.ray a=c.ray b ∧ c.state a=c.state b

theorem trapped (e : a<b) (q : c.Match a b)
    (v : ∀u j,c.ray a-↑R≤j → Ruler.frame x (a+u) j=Ruler.frame x (b+u) j)
    (u : Nat) :
    c.ray (a+u)=c.ray a ∧ c.Match (a+u) (b+u) ∧ c.output (a+u)=c.output (b+u) := by
  have m : c.ray (a+u)=c.ray a ∧ c.Match (a+u) (b+u) := by
    induction u with
    | zero => exact ⟨rfl,q⟩
    | succ u ih =>
      obtain ⟨r,g,h⟩ := ih
      have step := c.update _ _ g h (fun j w => v u j (by omega))
      rw [←Nat.add_assoc,←Nat.add_assoc]
      have s := c.causal (a+u) (a+u+1) (by omega)
      have t := c.causal (a+u+1) (b+u) (by omega)
      exact ⟨by omega,step.1,step.2.1⟩
  exact ⟨m.1,m.2,(c.update _ _ m.2.1 m.2.2 (fun j g => v u j (by omega))).2.2⟩

def Locked (t : Nat) :=
  (∀v,t≤v → c.ray v=c.ray t) ∧ ∃u,u<t ∧ c.output u=c.output t

theorem lock (e : a<b) (g : b≤t) (q : c.Match a b)
    (v : ∀u j,c.ray a-↑R≤j → Ruler.frame x (a+u) j=Ruler.frame x (b+u) j) :
    c.Locked t := by
  have h (u : Nat) := c.trapped e q v u
  constructor
  · intro y l
    have m := (h (y-a)).1
    have n := (h (t-a)).1
    rw [Nat.add_sub_of_le (by omega)] at m n
    exact m.trans n.symm
  have m := (h (t-b)).2.2
  rw [Nat.add_sub_of_le g] at m
  exact ⟨a+(t-b),by omega,m⟩

def span (l : Int) := (c.ray 0-l).toNat+1

private theorem collide (g : l≤c.ray t) (h : p*(N*c.span l)+1≤t) :
    ∃i j,i<j ∧ p*j+1≤t ∧ c.Match (p*i+1) (p*j+1) := by
  let z (i : Nat) := p*min i (N*c.span l)+1
  have tick (i : Nat) : z i≤t := by
    have v := Nat.mul_le_mul_left p (Nat.min_le_right i (N*c.span l))
    unfold z;omega
  have bounds (i : Nat) : l≤c.ray (z i) ∧ c.ray (z i)≤c.ray 0 :=
    ⟨Int.le_trans g (c.causal _ _ (tick i)),c.causal _ _ (Nat.zero_le _)⟩
  let pos (i : Nat) := (c.ray (z i)-l).toNat
  let f (i : Nat) := (c.state (z i)).val+N*pos i
  have limit (i : Nat) : f i<N*c.span l := by
    have u := bounds i
    have r : pos i+1≤c.span l := by unfold span pos;omega
    have v := Nat.mul_le_mul_left N r
    rw [Nat.mul_succ] at v
    have a := (c.state (z i)).isLt
    unfold f;omega
  obtain ⟨i,j,e,b,q⟩ := Cascade.duplicate _ f limit
  have r : c.state (z i)=c.state (z j) := by
    apply Fin.ext
    have a := congrArg (fun w => w%N) q
    simpa only [f,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (c.state _).isLt] using a
  unfold f at q
  rw [r] at q
  have v : 0<N := Nat.lt_of_le_of_lt (Nat.zero_le _) (c.state 0).isLt
  have a := Nat.eq_of_mul_eq_mul_left v (Nat.add_left_cancel q)
  have u := bounds i
  have w := bounds j
  have d : c.Match (z i) (z j) := ⟨by unfold pos at a;omega,r⟩
  have m := tick j
  unfold z at d m
  rw [Nat.min_eq_left b] at d m
  rw [Nat.min_eq_left (by omega)] at d
  exact ⟨i,j,e,m,d⟩

theorem periodic (pos : 0<p) (g : l≤c.ray t) (h : p*(N*c.span l)+1≤t)
    (v : ∀i j u k,l-↑R≤k →
      Ruler.frame x (p*i+1+u) k=Ruler.frame x (p*j+1+u) k) : c.Locked t := by
  obtain ⟨i,j,e,b,q⟩ := c.collide g h
  have m : p*i<p*j := Nat.mul_lt_mul_of_pos_left e pos
  have r := c.causal (p*i+1) t (by omega)
  exact c.lock (by omega : p*i+1<p*j+1) b q (fun u k s => v i j u k (by omega))

end Cursor
end Rule30.Penta.Pursuit
