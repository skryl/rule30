import Rule30.TappedSelectRead

namespace Rule30.Ruler.Tapped
namespace Tracks

theorem Works.shift {q : Tracks} {p : Choice} (h : q.Works p) (m : Nat) :
    (q.later m).Works p := by
  refine ⟨h.stride,h.lag,?_,?_,?_⟩
  · intro n a
    simpa only [later,Nat.add_assoc] using h.write (m+n) a
  · intro n a
    simpa only [later,Nat.add_assoc] using h.left (m+n) a
  intro n a
  simpa only [later,Nat.add_assoc] using h.right (m+n) a

theorem low_pair (q : Tracks) (a b : Bool) :
    ∃ r<4, ∀ k, q.a (r+4*k)=a ∧ q.b (r+4*k)=b := by
  have one : ∃ r<2, q.a r=a := by
    by_cases eq : q.a 0=a
    · exact ⟨0,by decide,eq⟩
    exact ⟨1,by decide,(q.a1 0).trans
      ((show ∀ a b : Bool, a≠b → (!a)=b by decide) _ _ eq)⟩
  have two : ∃ r<4, q.a r=a ∧ q.b r=b := by
    obtain ⟨r,lt,v⟩ := one
    by_cases eq : q.b r=b
    · exact ⟨r,by omega,v,eq⟩
    exact ⟨r+2,by omega,(q.a1.double r).trans v,(q.b2 r).trans
      ((show ∀ a b : Bool, a≠b → (!a)=b by decide) _ _ eq)⟩
  obtain ⟨r,lt,c,d⟩ := two
  refine ⟨r,lt,fun k => ?_⟩
  induction k with
  | zero => exact ⟨c,d⟩
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,q.b2.double]
    rw [show r+4*k+4=r+4*k+(1+1)+(1+1) by omega,q.a1.double,q.a1.double]
    exact ih

end Tracks

namespace Chain
open Tracks

variable (e : Engine) (i t : Nat)

/-- D is the very same physical tap as A in the next group, and the
next selector starts at the exact tick of the previous output. -/
def Armed (p : Choice) (exit : Bool) :=
  let q := wires e i t
  q.Works p ∧ q.b 0=p.base ∧ (q.a 0 ^^ p.polarity)=exit

def Runs (e : Engine) (i t : Nat) : Nat → Prop
  | 0 => ∃ p, Armed e i t p true
  | n+1 => ∃ p, Armed e i t p false ∧ Runs e (i+2) (atStep e i t p.stride) n

theorem choose (exit : Bool) :
    ∃ p r, r<4 ∧ ∀ k, Armed e i (atStep e i t (r+4*k)) p exit := by
  let q := wires e i t
  obtain ⟨p,w⟩ := q.configure
  obtain ⟨r,lt,h⟩ := q.low_pair (exit ^^ p.polarity) p.base
  refine ⟨p,r,lt,fun k => ?_⟩
  unfold Armed
  rw [← Tapped.later]
  dsimp only
  obtain ⟨a,b⟩ := h k
  refine ⟨w.shift _,?_,?_⟩
  · simpa only [Tracks.later,Nat.add_zero] using b
  change (q.a (r+4*k+0) ^^ p.polarity)=exit
  rw [Nat.add_zero,a];simp

theorem schedule (n : Nat) :
    ∃ k<4^(n+1), Runs e i (atStep e i t k) n := by
  induction n generalizing i t with
  | zero =>
    obtain ⟨p,r,lt,h⟩ := choose e i t true
    exact ⟨r,lt,p,h 0⟩
  | succ n ih =>
    obtain ⟨p,r,lt,h⟩ := choose e i t false
    obtain ⟨m,small,suffix⟩ := ih (i+2) (atStep e i t (r+p.stride))
    refine ⟨r+4*m,by rw [Nat.pow_succ _ (n+1)];omega,p,h m,?_⟩
    have eq : atStep e i (atStep e i t (r+4*m)) p.stride =
        atStep e (i+2) (atStep e i t (r+p.stride)) m := by
      have f : e.spacing (i+2)=e.spacing i*4 := by
        simp [Engine.spacing,Nat.pow_add,Nat.mul_assoc]
      unfold atStep
      rw [f,Nat.mul_assoc,Nat.add_assoc,Nat.add_assoc,← Nat.mul_add,← Nat.mul_add,
        show r+4*m+p.stride=r+p.stride+4*m by omega]
    rw [eq];exact suffix

variable {e i t}

theorem writes {p : Choice} {exit : Bool} (h : Armed e i t p exit) :
    let x := frame e.x t
    let y := frame e.x (atStep e i t p.stride)
    y (e.fromSite (i+1))=(x (e.fromSite (i+1)) ^^ exit) ∧
    y (e.fromSite (i+2))=(x (e.fromSite (i+2)) ^^ !exit) := by
  obtain ⟨w,b,s⟩ := h
  have p := w.write 0 b
  rw [s,Nat.zero_add] at p
  simpa only [wires,bitAt,row,atStep,Nat.mul_zero,Nat.add_zero] using p

theorem switching {p : Choice} {exit : Bool} (h : Armed e i t p exit) :
    let x := frame e.x t
    let y := frame e.x (atStep e i t p.stride)
    ∃ z, OneTap e i x z ∧
      (∀ l, l<e.fromSite (i+3) ∨ e.fromSite i<l → z l=x l) ∧
      frame z (e.spacing i*p.stride) (e.fromSite (i+1))≠y (e.fromSite (i+1)) ∧
      frame z (e.spacing i*p.stride) (e.fromSite (i+2))≠y (e.fromSite (i+2)) := by
  have v := Select.switch h.1 0 h.2.1
  simpa only [Select.probe,row,atStep,Nat.mul_zero,Nat.add_zero,← add] using v

end Chain
end Rule30.Ruler.Tapped
