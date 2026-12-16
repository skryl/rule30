import Rule30.FlarePinPassage

/-! The alarm check including the entire pre-intervention prefix.
A low decision gives the reference column forever. A high decision gives
the first occurrence of 00 and the first missing high at a common date. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin.Passage
set_option Elab.async false
variable {x : Row} {a : Int} {t d : Nat}

def pair (m : Nat → Bool) (v : Nat) := m v=false ∧ m (v+1)=false

structure Verdict (m : Nat → Bool) (b : Bool) (n : Nat) : Prop where
  detects : (∃v,pair m v) ↔ b=true
  live : b=false → ∀v,m v=Column.Heartbeat.high 0 v
  first : b=true → pair m (n-1) ∧ ∀v<n-1,¬pair m v
  missed : b=true → 11≤n ∧ m (n-11)=true ∧ m n=false ∧
    ∀v,11≤v → v<n → m v=m (v-11)

theorem record (w : Port (run x t) a) (f : Fits t a) :
    Verdict (fun v => run x v 2) (run x t a) (t+2*a.toNat-3) := by
  refine ⟨alarm f w,?_,?_,?_⟩
  · intro z
    exact Column.Heartbeat.forever (f.ready w) (shut f w z)
  · intro z
    rw [show t+2*a.toNat-3-1=t+2*a.toNat-4 by omega]
    exact (arrival f w z).1
  intro z
  obtain ⟨⟨p,q,r⟩,s⟩ := (arrival f w z).2
  exact ⟨p,q,r,s⟩

theorem toggle (w : Port (run x (t+d)) (a-↑d)) (f : Fits (t+d) (a-↑d))
    (h : Open x t a d) :
    Verdict (movie x t a) (!run x (t+d) (a-↑d)) (t+d+2*(a-↑d).toNat-3) := by
  rw [show movie x t a=(fun v => run (witness x t a) v 2) by
    funext v;exact measured w f v,←carries h (Nat.le_refl d)]
  exact record (retained w) f

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin.Passage
