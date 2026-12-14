import Rule30.RayListen

/-!
Only the 2p changes in a receiver window are needed. The initial bit
may be either value. The decoder recovers the source and the two
signals by which the source itself is driven.
-/
namespace Rule30.Listen
open Ruler (frame)
open Transit.West (trace)

def sample (p : Nat) (w : Film) : Film := fun t => change w (t%(2*p))

def leading (p : Nat) (f : Film) (t : Nat) : Nat → Bool
  | 0 => f t
  | n+1 => if f t && f (t+p) then !(leading p f (t+1) n) else f t

/-- The two cells at the left edge of the source. -/
def decode (p : Nat) (w : Film) (t : Nat) : Bool × Bool :=
  let f := sample p w
  (leading p f t p, f t && f (t+p))

/-- The input carried by the first two cells beyond the control. -/
def incoming (p : Nat) (w : Film) (t : Nat) : Bool × Bool :=
  let y := decode p w
  ((y t).2,(y t).1 ^^ (y (t+1)).1)

variable {x y : Row} {j k : Int} {p : Nat}

namespace Clock
variable (h : Clock x j p)
include h

theorem sampled :
    sample p (record x j)=change (record x j) := by
  funext t
  have repeat_at (k : Nat) :
      change (record x j) (t%(2*p)+2*p*k)=change (record x j) (t%(2*p)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,h.cycles,ih]
  have v := repeat_at (t/(2*p))
  rw [Nat.mod_add_div] at v
  exact v.symm

private theorem find (t n : Nat) (e : ∃ i<n, frame x (t+i) (j+1)=false) :
    leading p (change (record x j)) t n = frame x t j := by
  induction n generalizing t with
  | zero => obtain ⟨i,a,_⟩:=e; omega
  | succ n ih =>
    rw [leading,h.read]
    cases a : frame x t (j+1) with
    | false => simp [action,a]
    | true =>
      obtain ⟨i,l,b⟩:=e
      cases i with
      | zero => simp [a] at b
      | succ i =>
        rw [show t+(i+1)=t+1+i by omega] at b
        rw [ih _ ⟨i,by omega,b⟩,high _ a]
        simp

theorem decoded (t : Nat) :
    decode p (record x j) t=(frame x t j,frame x t (j+1)) := by
  simp only [decode,h.sampled,h.read,h.find t p (h.clear t)]

theorem received (t : Nat) :
    incoming p (record x j) t=trace x (j+1) t := by
  rw [incoming]
  rw [h.decoded,h.decoded,Transit.West.tick]
  unfold trace Transit.West.visible Transit.West.pair localRule
  rw [show j+1+1=j+2 by omega]
  exact Prod.ext rfl ((show ∀ a b : Bool, (a ^^ (a ^^ b))=b by decide) _ _)

end Clock

/-- Two observations agree up to a possible complement of the
whole window exactly when their changes agree throughout it. -/
def Same (p : Nat) (a b : Film) :=
  ∀ t<2*p, change a t=change b t

theorem Same.sampled {a b : Film} (e : Same p a b) (pos : 0<p) :
    sample p a=sample p b := by
  funext t
  exact e _ (Nat.mod_lt _ (by omega))

theorem same_iff (h : Clock x j p) (g : Clock y k p) :
    Same p (record x j) (record y k) ↔ ∀ t,
      (frame x t j,frame x t (j+1))=(frame y t k,frame y t (k+1)) := by
  constructor
  · intro e t
    rw [← h.decoded,← g.decoded]
    simp only [decode,e.sampled h.pos]
  · intro e t _
    rw [action,action]
    exact congrArg (fun z : Bool × Bool => z.1 || z.2) (e t)

end Rule30.Listen
