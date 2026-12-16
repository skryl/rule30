import Rule30.QueueVetoFuseTrackHistoryStep

/-! Find the unique leftmost disagreement and propagate the two
estimates for an arbitrary number of ordinary ticks. -/
namespace Rule30.QueueVeto.FuseTrack.History
open Rotor.Front.Pair.Compass.Queue.Flare
set_option maxRecDepth 8192
set_option Elab.async false

def Field (x : Row) (q a : Int) := ∀ i<a,x i=bit (q+i)
def Spot (x : Row) (q a : Int) := Edge x a (q+a)
def mark (x : Row) (q a : Int) : Int := ↑(rate x a (q+a))

variable {x : Row} {q a b : Int}

theorem Field.base (f : Field x q a) : Base x a (q+a) := by
  intro i l
  rw [f i l];congr 1;omega

theorem field (f : Base x a (q+a)) : Field x q a := by
  intro i l
  rw [f i l];congr 1;omega

theorem locate (f : Field x q a) (n : Nat) :
    Field x q (a+↑n) ∨ ∃ i,a≤i ∧ Spot x q i := by
  induction n with
  | zero => exact .inl (by simpa using f)
  | succ n ih =>
    rcases ih with g|g
    · by_cases h : x (a+↑n)=bit (q+(a+↑n))
      · left
        intro i l
        by_cases u : i=a+↑n
        · rwa [u]
        exact g i (by omega)
      exact .inr ⟨_,by omega,g.base,h⟩
    exact .inr g

theorem Spot.next (h : Spot x q a) : ∃ b,Spot (step x) (q+39) b := by
  have r := h.1.next (d:=true) (by simp)
  rw [show back true=1 from rfl,show q+a+39-1=q+39+(a-1) by omega] at r
  rcases locate (field r) 34 with g|⟨b,_,u⟩
  · have v := Back.prior g.base
    apply False.elim
    apply h.2
    rw [v _ (by omega)];congr 1;omega
  exact ⟨b,u⟩

def Cost (a b r s : Int) :=
  (s<14 → r<14 ∧ a+r≤b+s) ∧ (14≤r → 14≤s ∧ b-s≤a-r)

theorem Spot.cost (h : Spot x q a) (g : Spot (step x) (q+39) b) :
    Cost a b (mark x q a) (mark (step x) (q+39) b) := by
  unfold Spot at h g
  rw [show q+39+b=q+a+39+(b-a) by omega] at g
  have l := h.lower g
  have k := h.allowed g
  unfold Cost mark
  rw [show q+39+b=q+a+39+(b-a) by omega]
  unfold Allow at k
  split at k <;> omega

theorem Cost.join {c r s t : Int} (h : Cost a b r s) (g : Cost b c s t) :
    Cost a c r t := by unfold Cost at *;omega

theorem Spot.walk (h : Spot x q a) (t : Nat) :
    ∃ b,Spot (run x t) (q+39*↑t) b ∧
      Cost a b (mark x q a) (mark (run x t) (q+39*↑t) b) := by
  induction t with
  | zero =>
    rw [run,Int.natCast_zero,Int.mul_zero,Int.add_zero]
    exact ⟨a,h,by unfold Cost;omega⟩
  | succ t ih =>
    obtain ⟨b,g,s⟩ := ih
    obtain ⟨c,w⟩ := g.next
    rw [run,show q+39*↑(t+1:Nat)=q+39*↑t+39 by omega]
    exact ⟨c,w,s.join (g.cost w)⟩

end Rule30.QueueVeto.FuseTrack.History
