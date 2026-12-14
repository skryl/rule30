import Rule30.TransitInstructionFront
import Rule30.TransitFrontRegister

/-!
All the instruction pairs occur on one common, uninterrupted clock.
At any chosen pair of commands, arbitrary finite contents are possible
simultaneously at the higher carry rays. Every such observation repeats
infinitely often.
-/
namespace Rule30.Transit.Instruction
open Ruler Arithmetic
open Center (Edge)
open Front (Rays)

def register (x : Row) (j : Int) (k : Nat) := read (frame x (5*k)) j
def current (x : Row) (j : Int) (k : Nat) := decode (frame x (5*k)) j 5

theorem clock (x : Row) (j : Int) (k : Nat) :
    register x j (k+1) = (current x j k).act (register x j k) := by
  rw [register,Nat.mul_succ,add,execute]
  rfl

def Event (x : Row) (r : Nat → Int) (i : Nat) (j : Int)
    (v : Block) (f g : Op) (n : Nat) (w : Tape) (k : Nat) :=
  register x j k=v ∧ current x j k=f ∧ current x j (k+1)=g ∧
    ∀ u, u<n → frame x (5*k) (r (i+u))=w u

def All (x : Row) (p : Nat) (r : Nat → Int) (i : Nat) (j : Int) :=
  ∀ v f g n w, ∃ k, ∀ d, Event x r i j v f g n w (k+p*2^(i+n)*d)

variable {x : Row} {p i n t k : Nat} {r : Nat → Int} {a b j : Int}
  {v : Block} {f g : Op} {w : Tape}

theorem Event.result (h : Event x r i j v f g n w k) :
    register x j (k+1)=f.act v ∧ register x j (k+2)=g.act (f.act v) := by
  have fst : register x j (k+1) = f.act v := by rw [clock,h.1,h.2.1]
  exact ⟨fst,by rw [clock,h.2.2.1,fst]⟩

private theorem coprime (unit : p%5 ≠ 0) (q : Nat) : (p*2^q)%5 ≠ 0 := by
  induction q with
  | zero => simpa
  | succ q ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_mod]
    omega

private theorem align (t z : Nat) (unit : z%5≠0) :
    ∃ d k, ∀ a, t+z*(d+5*a)=5*(k+z*a) := by
  let d := (5-t%5)*(z%5)^3%5
  have inv : ∀ u v : Fin 5, v.val≠0 →
      (u.val+v.val*((5-u.val)*v.val^3%5))%5=0 := by decide
  have ok : (t+z*d)%5=0 := by
    rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt (show d<5 by unfold d;omega),Nat.add_mod_mod]
    exact inv ⟨t%5,by omega⟩ ⟨z%5,by omega⟩ unit
  refine ⟨d,(t+z*d)/5,fun a => ?_⟩
  rw [Nat.mul_add,Nat.mul_add 5,← Nat.add_assoc,
    show z*(5*a)=5*(z*a) by rw [← Nat.mul_assoc,Nat.mul_comm z 5,Nat.mul_assoc]]
  omega

theorem recurring (h : Rays x p r) (unit : p%5≠0) (left : r i<j)
    (pair : Pair (frame x t) j 5 v f g) (n : Nat) (w : Tape) :
    ∃ k, ∀ d, Event x r i j v f g n w (k+p*2^(i+n)*d) := by
  let m := Front.find x p r i t w n
  obtain ⟨a,k,aligned⟩ := align (t+p*2^i*m) (p*2^(i+n)) (coprime unit _)
  refine ⟨k,fun d => ?_⟩
  let z := m+2^n*(a+5*d)
  let u := t+p*2^i*z
  have same : u=5*(k+p*2^(i+n)*d) := by
    unfold u z
    rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc (p*2^i),
      Nat.mul_assoc p (2^i) (2^n),← Nat.pow_add,aligned]
  have safe (q : Int) (l : j≤q) : frame x u q=frame x t q :=
    h.right i t z (by omega)
  have data : read (frame x u) j=v := by
    rw [← pair.1,read,read,safe _ (by omega),safe _ (by omega)]
  have cmd : Pair (frame x u) j 5 v f g := by
    rw [← data]
    exact pair.transfer (fun q l _ => (safe q (by omega)).symm)
  rw [Event,register,current,current,Nat.mul_succ,add,← same]
  exact ⟨data,cmd.2.1,cmd.2.2,fun y lt => h.appears i t n (a+5*d) w y lt⟩

theorem all (h : Rays x p r) (unit : p%5≠0) (e : Edge x a)
    (far : j+196608≤a) (left : r i<j) : All x p r i j := by
  intro v f g n w
  obtain ⟨_,_,_,pair⟩ := front e far v f g
  exact recurring h unit left pair n w

theorem complete (e : Edge x a) (stop : ∀ k>b, x k=false) :
    ∃ r, Rays x 1 r ∧
      (∀ j, j+196608≤a → ∀ i, r i<j → All x 1 r i j) ∧
      ∀ i : Nat, b+196608≤a+↑i → All x 1 r (i+1) (r i) := by
  obtain ⟨r,h,u⟩ := Front.finite e stop 1 (by decide)
  refine ⟨r,h,fun _ far _ left => all h (by decide) e far left,
    fun i le => all h (by decide) e ?_ (h.lower i)⟩
  have := h.upper i
  have := u 0
  omega

end Rule30.Transit.Instruction
