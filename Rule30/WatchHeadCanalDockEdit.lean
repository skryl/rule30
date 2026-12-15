import Rule30.WatchHeadCanalDockLive

/-! Each input toggle is a single physical cell. Flipping that
ray at any tick up to its test also reverses the decision there.
The earlier absence of alarm survives the diagnostic. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock
open Compass.Pulse (Word)

variable {s : Deck} (n : Nat) {w : Word} {j : Nat}

theorem singleton (k : Covered s w.length) (l : j<w.length) :
    (s.code n).row (input n (w.set j (!w[j])))=
      flip ((s.code n).row (input n w)) (pin n w.length j) := by
  rw [s.placed,s.placed]
  let v := w.set j (!w[j])
  have e : v.length=w.length := List.length_set
  funext x
  change s.board n v x=flip (s.board n w) (pin n w.length j) x
  rw [flip,trial]
  by_cases h : x=pin n w.length j
  · have q := s.letter n v j (by omega) (k j l).bound
    rw [show v[j]'(by omega)=(!w[j]) from List.getElem_set_self _,e] at q
    rw [if_pos h,h,q,s.letter n w j l (k j l).bound]
    simp
  have t : s.toggle n v x=s.toggle n w x := by
    apply Bool.eq_iff_iff.mpr
    rw [s.changed,s.changed,e]
    apply exists_congr
    intro i
    by_cases r : j=i
    · subst i;simp [h]
    rw [show v[i]?=w[i]? from List.getElem?_set_ne r]
  rw [if_neg h,Deck.board,Deck.board,e,t]

def edited (s : Deck) (n : Nat) (w : Word) (j t : Nat) :=
  let a := s.sender n w
  flip (run a.x t) (a.tap (address j)+↑t)

theorem change (k : Covered s w.length) (h : Grid.ready w j) (l : j<w.length) (t i : Nat) :
    let x := s.sender n w
    Rightmost (run (edited s n w j t) i) (run x.x (t+i))
      (-↑(time n w.length+offset j:Nat)+↑t+↑i) := by
  intro x
  have p := s.tuned n w k h l
  have r := p.position (k j l) x rfl rfl
  rw [run_add,←r]
  apply Rightmost.after
  change Rightmost (flip (run x.x t) (x.tap (address j)+↑t)) (run x.x t) _
  constructor
  · rw [flip,trial,if_pos rfl]
    cases run x.x t (x.tap (address j)+↑t) <;> decide
  intro i hi
  rw [flip,trial,if_neg (by omega)]

theorem during (k : Covered s w.length) (h : Grid.ready w j) (l : j<w.length)
    {t : Nat} (q : t≤time n w.length+offset j) :
    let x := edited s n w j t
    let r := time n w.length+offset j-t
    (∀ i<r, ¬detector.fires (run x i)) ∧ (detector.fires (run x r) ↔ w[j]=false) := by
  intro x r
  have p := s.tuned n w k h l
  constructor
  · intro i hi e
    rw [matchesAt] at e
    apply p.before (t+i) (by unfold r at hi;omega)
    rw [matchesAt]
    intro z
    exact ((change n k h l t i).2 _ (by unfold r at hi;omega)).symm.trans (e z)
  have f := change n k h l t r
  rw [show t+r=time n w.length+offset j by unfold r;omega,
    show (-↑(time n w.length+offset j:Nat):Int)+↑t+↑r=0 by unfold r;omega] at f
  have e : run x r 0=(!run (s.board n w) (time n w.length+offset j) 0) :=
    Bool.eq_not_of_ne f.1
  rw [p.gate (k j l) _ f.2,e,p.literal (k j l),Bool.not_not]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock
