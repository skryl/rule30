import Rule30.Carrier
import Rule30.Locality

/-!
A moving two-cell latch. At the right end of a blank interval
it keeps the OR of its two original bits. If a high bit arrives
at the correct parity, the output loses all dependence on those
two old bits forever. The incoming data farther left are arbitrary.
-/
namespace Rule30.Transit.Stream
open Carrier (ray advance Agree)

variable {x y : Row} {a : Int} {s t : Nat}

/-- The old marker and accumulated answer no longer matter. If the
marker still differs the answer is already high, and either it stays
high or the next input also merges the two marker values. -/
structure Joined (x y : Row) (a : Int) : Prop where
  before : Agree (a-2) x y
  answer : x a=y a
  safe : x (a-1)=y (a-1) ∨ x a=true

theorem Joined.next (h : Joined x y a) : Joined (ray x 1) (ray y 1) a := by
  have g (w : Row) (i : Int) : ray w 1 i=localRule (w (i-2)) (w (i-1)) (w i) := by
    simpa only [show ray w 0=w by funext j;simp [ray,run]] using advance w 0 i
  have p := h.before (a-3) (by omega)
  have q := h.before (a-2) (by omega)
  refine ⟨h.before.after 1,?_,?_⟩
  · simp only [g,q,h.answer]
    rcases h.safe with e|e
    · rw [e]
    rw [← h.answer,e]
    simp [localRule]
  simp only [g,
    show a-1-2=a-3 by omega,show a-1-1=a-2 by omega,p,q]
  rcases h.safe with e|e
  · exact Or.inl (by rw [e])
  cases b : y (a-2)
  · exact Or.inr (by simp [localRule,e])
  exact Or.inl (by simp [localRule])

theorem Joined.forever (h : Joined x y a) (t : Nat) : Joined (ray x t) (ray y t) a := by
  induction t with
  | zero =>
    have z (w : Row) : ray w 0=w := by funext i;simp [ray,run]
    rwa [z,z]
  | succ t ih => rw [Carrier.add,Carrier.add];exact ih.next

/-- Before contact the latch is undriven. At tick s, its two
left neighbors can be read from the first two sites of their cones. -/
def Empty (x : Row) (a : Int) (s : Nat) :=
  ∀ i, a-↑(2*s)-2≤i → i≤a-2 → x i=false

theorem Empty.short (h : Empty x a s) (le : t≤s) : Empty x a t :=
  fun i l r => h i (by omega) r

private theorem quiet (lo : ∀ i, a-2*↑s≤i → i≤a → x i=false) :
    ray x s a=false := by
  induction s generalizing a with
  | zero => simpa [ray,run] using lo a (by omega) (by omega)
  | succ s ih =>
    rw [advance,ih (a:=a-2) (fun i l r => lo _ (by omega) (by omega)),
      ih (a:=a-1) (fun i l r => lo _ (by omega) (by omega)),
      ih (a:=a) (fun i l r => lo _ (by omega) (by omega))]
    rfl

theorem Empty.low (h : Empty x a s) : ray x s (a-2)=false :=
  quiet (fun i l r => h i (by omega) r)

theorem Empty.first (h : Empty x a s) :
    ray x s (a-3)=x (a-↑(2*s)-3) := by
  induction s generalizing a with
  | zero => simp [ray,run]
  | succ s ih =>
    have b : Empty x (a-2) s := fun i l r => h i (by omega) (by omega)
    rw [advance,show a-3-2=a-2-3 by omega,ih b,
      quiet (a:=a-3-1) (fun i l r => h i (by omega) (by omega)),
      quiet (a:=a-3) (fun i l r => h i (by omega) (by omega)),
      show a-2-↑(2*s)-3=a-↑(2*(s+1))-3 by omega]
    simp [localRule]

theorem Empty.wait (h : Empty x a s) :
    ray x s (a-1)=x (a-1) ∧
    (ray x s (a-1) || ray x s a) = (x (a-1) || x a) := by
  induction s with
  | zero => simp [ray,run]
  | succ s ih =>
    have prev := h.short (show s≤s+1 by omega)
    obtain ⟨p,q⟩ := ih prev
    rw [advance,advance,show a-1-2=a-3 by omega,show a-1-1=a-2 by omega,
      prev.first,h _ (by omega) (by omega),prev.low,← q]
    simp [localRule,p]

theorem Empty.read (h : Empty x a s) : ray x (s+1) a=(x (a-1) || x a) := by
  rw [advance,h.low,localRule,h.wait.2]
  simp

theorem Empty.marker (h : Empty x a s) :
    ray x (s+1) (a-1)=(x (a-↑(2*s)-3) ^^ x (a-1)) := by
  rw [advance,show a-1-2=a-3 by omega,show a-1-1=a-2 by omega,
    h.first,h.low,h.wait.1]
  simp [localRule]

theorem Empty.contact (h : Empty x a s) (hit : x (a-↑(2*s)-3)=true) :
    ray x (s+2) a= !ray x (s+1) (a-2) := by
  rw [advance,h.marker,hit,h.read]
  exact (show ∀ u v w : Bool, localRule u (true ^^ v) (v || w) = !u by decide) _ _ _

/-- One blank interval with a high endpoint is enough for permanent
agreement from tick s+2, regardless of later incoming signals. -/
theorem Empty.lock (h : Empty x a s) (hit : x (a-↑(2*s)-3)=true)
    (same : Agree (a-2) x y) (le : s+2≤t) : ray x t a = ray y t a := by
  have q : Empty y a s := fun i lo hi => (same i hi).symm.trans (h _ lo hi)
  have hy : y (a-↑(2*s)-3)=true := (same _ (by omega)).symm.trans hit
  have e := same.after (s+1) (a-2) (by omega)
  have j : Joined (ray x (s+2)) (ray y (s+2)) a := by
    refine ⟨same.after _,?_,?_⟩
    · rw [h.contact hit,q.contact hy,e]
    cases u : ray x (s+1) (a-2)
    · exact Or.inr (by simp only [h.contact hit,u,Bool.not_false])
    left
    rw [advance x (s+1),advance y (s+1),show a-1-1=a-2 by omega,
      same.after (s+1) (a-1-2) (by omega),← e,u]
    simp [localRule]
  rw [show t=s+2+(t-(s+2)) by omega,Carrier.add x (s+2),Carrier.add y (s+2)]
  exact (j.forever _).answer

end Rule30.Transit.Stream
