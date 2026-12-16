import Rule30.QueueDialBank

/-! An arbitrarily long interval of causal veto dates on a
single fixed moving ray. On a separate bank of initial contacts
all assignments are allowed, independently and simultaneously. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Corridor.Band
open Tower.Sentry.Canal
open Watched.Control.Seven.Edge.Sound.Port.Vertical (three)
open Compass.Pulse (Word)

def sample (n : Nat) : Band :=
  let k := 5017+1066*(1+2*n)
  let m := depth (k+1)
  ⟨k,m+6,n,m,by have := (bounds (k+1)).1;unfold k at *;omega,
    by unfold m;omega,Nat.le_refl _⟩

variable (a : Band)

theorem long (n : Nat) (w : Word) :
    let b := sample n
    let c := b.read w
    b.count=n ∧ Binary.Loaded c table ∧
    Watched.Control.Seven.Edge.Sound.Port.Vertical.first (three c.x) b.first ∧
    ∀i≤n,
      let t := c.P*(b.last-i)
      let z := c.tap (b.cmd+1)+↑t
      t+1<b.first ∧ run c.x t z=true ∧
      (∀j,trialAt c.x t z j=Tower.Sentry.Canal.clock j) ∧
      ∀j,¬triple (trialAt c.x t z) j := by
  let b := sample n
  refine ⟨rfl,b.data w,?_,?_⟩
  · rw [(b.clockData w).2]
    exact b.report
  intro i h
  have l : i≤b.count := h
  have q := (b.control w l).1
  dsimp only
  rw [q,b.ray,(b.clockData w).2]
  exact b.raw l

theorem switches (f : Nat → Bool) (h : ∀i≥a.room,f i=false) :
    (∀i<a.room,set a.row f (pin i)=f i) ∧
    (Crossing.read (set a.row f) ↔ ∀i,f i=false) := by
  have q := margin a.reached
  refine ⟨bit q f,?_,?_⟩
  · rintro ⟨s,b⟩ i
    by_cases l : i<a.room
    · cases v : f i
      · rfl
      exact False.elim (vetoed q f i l v s b)
    exact h i (by omega)
  intro r
  rw [same f r]
  exact ⟨a.first,a.report.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Corridor.Band
