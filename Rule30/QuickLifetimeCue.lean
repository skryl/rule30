import Rule30.QuickLifetimeLayout

/-!
A second way to read the controller uses two eight-cell words.
The last bit, at site 8, is both readable and writable exactly at
each report. These report times do not use an external phase test.
-/
namespace Rule30.Quick.Seven.Life
open Lifetime (InBox states ground cmd Stored)
open Decade (packed)

def moment (v : Bool) := if v then 1 else 13
def Phase (v : Bool) (d : Nat) (u : Row) :=
  ∃ x, InBox x (states v d) ∧ u=packed (ground (11+d)) x
def Node (v : Bool) (u : Row) := Phase v (moment v) u

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem check_cue : ∀ v : Bool, ∀ d : Fin 15, ∀ i : Fin (states v d.val).size,
    let x := (states v d.val).get i.val
    (x%256=45 ∨ x%256=234 ↔ d.val=moment v) ∧
    (d.val=moment v → x.testBit 7=(!v)) := by
  decide +kernel

variable {v : Bool} {d : Nat} {u : Row}

theorem position (a : Phase v d u) (l : d<15) :
    (Cue u ↔ d=moment v) ∧ (d=moment v → u 8=(!v)) := by
  obtain ⟨x,⟨i,e⟩,rfl⟩ := a
  have p := check_cue v ⟨d,l⟩ i
  dsimp only at p
  have r : (x%65536).testBit 7=x.testBit 7 := (Agree.truncate x 16 7 (by decide)).symm
  rw [←e,show x%65536%256=x%256 by omega,r] at p
  rw [cue]
  exact p

theorem moment_bound (v : Bool) : 0<moment v ∧ moment v<15 := by cases v <;> decide

theorem marked (a : Node v u) : Cue u ∧ u 8=(!v) :=
  ⟨(position a (moment_bound _).2).1.mpr rfl,(position a (moment_bound _).2).2 rfl⟩

theorem forward (a : Phase v d u) (t : Nat) (l : d+t≤15) :
    Phase v (d+t) (run u t) := by
  induction t with
  | zero => exact a
  | succ t ih =>
    obtain ⟨x,p,e⟩ := ih (by omega)
    have y := Lifetime.next p (by omega)
    refine ⟨_,y.2,?_⟩
    rw [run,e,Lifetime.step _ y.1,show 11+(d+t)+1=11+(d+(t+1)) by omega]

theorem rollover (a : Phase v 15 u) : Stored (!v) u := by
  obtain ⟨x,p,e⟩ := a
  rw [Lifetime.period] at e
  exact ⟨_,Lifetime.again p,e⟩

def Crossing (u : Row) (n : Nat) (w : Bool) :=
  Node w (run u n) ∧ ∀ t, 0<t → t<n → ¬Cue (run u t)

theorem begins (h : Stored v u) : Node v (run u (moment v)) ∧
    ∀ t, t<moment v → ¬Cue (run u t) := by
  have a : Phase v 0 u := h
  have l := moment_bound v
  constructor
  · simpa [Node] using forward a (moment v) (by omega)
  intro t y
  exact fun z => absurd ((position (forward a t (by omega)) (by omega)).1.mp z) (by omega)

theorem append {z : Row} {n : Nat}
    (q : run u n=z) (a : Stored v z)
    (p : ∀ t, 0<t → t<n → ¬Cue (run u t)) :
    Crossing u (n+moment v) v := by
  obtain ⟨b,y⟩ := begins a
  refine ⟨by rw [run_add,q];exact b,?_⟩
  intro t l f
  by_cases s : t<n
  · exact p t l s
  rw [show t=n+(t-n) by omega,run_add,q]
  exact y _ (by omega)

theorem ordinary (h : Node v u) :
    Crossing u (15-moment v+moment (!v)) (!v) := by
  have l := moment_bound v
  have a := forward h (15-moment v) (by omega)
  rw [show moment v+(15-moment v)=15 by omega] at a
  apply append rfl (rollover a)
  intro t m n e
  have p := forward h t (by omega)
  have := (position p (by omega)).1.mp e
  omega

end Rule30.Quick.Seven.Life
