import Rule30.TransitWestPort

/-!
A raw two-cell pulse can reach a target through an arbitrarily long
even gap. The target is undisturbed until contact. This lemma works
on *all* rows, so the pulse interpretation does not require any
assumptions on the context supplying the two control cells.
-/
namespace Rule30.Transit.Link
open Ruler (frame)

def pulse (x : Row) (j : Int) (s : Nat) := x (j+2*s+1) || x (j+2*s+2)
def Quiet (x : Row) (j : Int) (s : Nat) :=
  ∀ k : Int, j<k → k≤j+2*s → x k=false

variable {x : Row} {j : Int} {s t : Nat}

theorem Quiet.hold (h : Quiet x j s) (le : t≤s) : frame x t j=x j := by
  induction t generalizing j s with
  | zero => rw [Ruler.origin]
  | succ t ih =>
    have p : Quiet x (j+1) (s-1) := fun k l u => h k (by omega) (by omega)
    have q : Quiet x (j+2) (s-1) := fun k l u => h k (by omega) (by omega)
    rw [West.tick,ih h (by omega),ih p (by omega),ih q (by omega),
      h (j+1) (by omega) (by omega),h (j+2) (by omega) (by omega)]
    simp [localRule]

private theorem one (x : Row) (j : Int) :
    frame x 1 j=localRule (x j) (x (j+1)) (x (j+2)) := by
  rw [show 1=0+1 by rfl,West.tick,Ruler.origin]

theorem Quiet.next (h : Quiet x j (s+1)) : Quiet (frame x 1) j s := by
  intro k l u
  rw [one,h _ l (by omega),h _ (by omega) (by omega),h _ (by omega) (by omega)]
  rfl

theorem Quiet.propagate (h : Quiet x j (s+1)) :
    pulse (frame x 1) j s=pulse x j (s+1) := by
  rw [pulse,pulse,one,one,h (j+2*s+1) (by omega) (by omega),
    h (j+2*s+2) (by omega) (by omega),show j+2*s+1+1=j+2*s+2 by omega,
    h (j+2*s+2) (by omega) (by omega),show j+2*s+1+2=j+2*(↑(s+1:Nat):Int)+1 by omega,
    show j+2*s+2+1=j+2*(↑(s+1:Nat):Int)+1 by omega,
    show j+2*s+2+2=j+2*(↑(s+1:Nat):Int)+2 by omega]
  simp [localRule]

theorem Quiet.write (h : Quiet x j s) : frame x (s+1) j=(x j ^^ pulse x j s) := by
  induction s generalizing x with
  | zero => simp [one,pulse,localRule]
  | succ s ih =>
    rw [Nat.add_comm _ 1,Ruler.add,ih h.next,h.hold (by omega),h.propagate]

/-- In a row with a high bit to the right of j, the search need
only extend as far as that high bit's pair. -/
def search (x : Row) (j a : Int) := Odometer.first (pulse x j) ((a-j-1).toNat/2)

theorem find {a : Int} (hi : j<a) (live : x a=true) :
    let s := search x j a
    j+2*s+1≤a ∧ Quiet x j s ∧ pulse x j s=true := by
  let m := (a-j-1).toNat/2
  have q : pulse x j m=true := by
    unfold pulse
    rcases show a=j+2*m+1 ∨ a=j+2*m+2 by unfold m;omega with e|e
    · rw [← e,live,Bool.true_or]
    rw [← e,live,Bool.or_true]
  obtain ⟨le,prev,last⟩ := Odometer.first_spec (pulse x j) m
  have hm : j+2*m+1≤a := by unfold m;omega
  change j+2*(Odometer.first (pulse x j) m:Int)+1≤a ∧ _
  refine ⟨by omega,?_,?_⟩
  · intro k l u
    let d := (k-j-1).toNat/2
    change k≤j+2*(Odometer.first (pulse x j) m:Int) at u
    have e : pulse x j d=false := prev d (by unfold d;omega)
    rw [pulse,Bool.or_eq_false_iff] at e
    rcases show k=j+2*d+1 ∨ k=j+2*d+2 by unfold d;omega with f|f
    · rw [f];exact e.1
    rw [f];exact e.2
  change pulse x j (Odometer.first (pulse x j) m)=true
  cases e : pulse x j (Odometer.first (pulse x j) m)
  · rw [last e,q] at e;contradiction
  rfl

end Rule30.Transit.Link
