import Rule30.Carrier
import Rule30.Center
import Rule30.Odometer
import Rule30.StripBits

/-!
In the left-moving frame, consecutive time profiles determine the
one immediately before them. A periodic prefix extending too far
from a live edge would force two equal pairs and then two equal
left edges. This gives a search bound independent of the rest of
the row, even when that row is infinite.
-/
namespace Rule30.Transit.Wake
open Carrier (ray Agree)
open Center (Edge)

def bound (p : Nat) := 2^(p+p)

def Same (x : Row) (p : Nat) (j k : Int) :=
  ∀ t, t<p → ray x t j=ray x t k ∧ ray x t (j-1)=ray x t (k-1)

def profile (x : Row) (p : Nat) (j : Int) : Nat → Bool :=
  fun t => if t<p then ray x t j else ray x (t-p) (j-1)

def code (x : Row) (p : Nat) (j : Int) :=
  StripBits.number (profile x p j) (p+p)

variable {x : Row} {a b j k : Int} {p : Nat}

theorem start (x : Row) : ray x 0=x := by
  funext j
  simp [ray,run]

theorem edge (h : Edge x a) (t : Nat) : Edge (ray x t) a :=
  ⟨(h.after t).1,fun j lo => (h.after t).2 _ (by omega)⟩

theorem code.small (x : Row) (p : Nat) (j : Int) : code x p j<bound p :=
  StripBits.small ..

theorem code.same (e : code x p j=code x p k) : Same x p j k := by
  have eq (t : Nat) (lo : t<p+p) : profile x p j t=profile x p k t := by
    unfold code at e
    rw [← StripBits.label (profile x p j) _ t lo,← StripBits.label (profile x p k) _ t lo,e]
  intro t lt
  exact ⟨by simpa only [profile,if_pos lt] using eq t (by omega),
    by simpa only [profile,if_neg (show ¬t+p<p by omega),Nat.add_sub_cancel] using
      eq (t+p) (by omega)⟩

theorem Same.prev (s : Same x p j k) (e : ray x p j=x j) (f : ray x p k=x k) :
    Same x p (j-1) (k-1) := by
  intro t lt
  have q : ray x (t+1) j=ray x (t+1) k := by
    by_cases early : t+1<p
    · exact (s _ early).1
    rw [show t+1=p by omega,e,f]
    have g := (s 0 (by omega)).1
    rwa [start] at g
  rw [Carrier.advance,Carrier.advance,(s t lt).1,(s t lt).2,localRule,localRule,
    Bool.xor_left_inj] at q
  rw [show j-1-1=j-2 by omega,show k-1-1=k-2 by omega]
  exact ⟨(s t lt).2,q⟩

theorem Same.before (s : Same x p j k) (r : Agree b (ray x p) x)
    (lo : j≤b) (hi : k≤b) (n : Nat) : Same x p (j-n) (k-n) := by
  induction n with
  | zero => simpa using s
  | succ n ih =>
    rw [show j-↑(n+1:Nat)=j-↑n-1 by omega,show k-↑(n+1:Nat)=k-↑n-1 by omega]
    exact ih.prev (r _ (by omega)) (r _ (by omega))

theorem obstruction (h : Edge x a) (pos : 0<p) :
    ¬Agree (a+bound p) (ray x p) x := by
  intro r
  obtain ⟨i,j,l,u,e⟩ := Cascade.duplicate (bound p) (fun i => code x p (a+i))
    (fun _ => code.small ..)
  have f := (code.same e).before r (by omega) (by omega) j
  have g := (f 0 pos).1
  rw [start,Int.add_sub_cancel,h.1,h.2 _ (by omega)] at g
  contradiction

end Rule30.Transit.Wake
