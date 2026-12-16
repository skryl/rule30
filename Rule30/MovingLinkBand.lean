import Rule30.MovingLinkDrop

/-! Each lower-rank witness can be located in a narrow band. The
certificate only checks two boundary cells on each side of a tick. -/
namespace Rule30.MovingLink.Angle
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal (bit same plate)
open Center.Reverse (word)

private def medium (a : Int) : Row := fun i => bit (a+i)

private theorem medium_at (a : Int) (t : Nat) (i : Int) :
    run (medium a) t i=bit (a+i-41*↑t) := by
  induction t generalizing i with
  | zero => simp [run,medium]
  | succ t ih =>
    have q := plate.rule (a+i-41*↑t)
    change localRule (bit (a+i-41*↑t-1)) (bit (a+i-41*↑t))
      (bit (a+i-41*↑t+1))=bit (a+i-41*↑t+ -40-1) at q
    rw [run,step,ih,ih,ih,show a+(i-1)-41*↑t=a+i-41*↑t-1 by omega,
      show a+(i+1)-41*↑t=a+i-41*↑t+1 by omega,q]
    congr 1
    omega

theorem band {x : Row} {d a : Int} {S A B : Nat}
    (h : ∀ t j, A≤t → t≤B → rank t j<rank S (d+1) →
      rank S (d+1)≤rank t j+106 → ¬Wrong x a t j) :
    Span x d S A B (ref a d S) := by
  have m : Span (medium a) d S A B (ref a d S) := by
    apply line
    intro t j _ _ _ w
    exact w (medium_at ..)
  have e (t : Nat) (j : Int) (l : A≤t) (r : t≤B)
      (k : j≤pos d S t) (q : pos d S t≤j+1) :
      run x t j=run (medium a) t j := by
    rw [medium_at]
    apply Classical.byContradiction
    unfold pos at k q
    exact h t j l r (by unfold rank;omega) (by unfold rank;omega)
  intro t l r
  obtain ⟨u,v⟩ := m t l r
  rw [←u,←v]
  constructor
  · simp only [word,Int.sub_add_cancel]
    rw [e t _ l (by omega) (by omega) (by omega),e t _ l (by omega) (by omega) (by omega)]
  have c := progress (slot S t)
  have a := pos_next d S t
  have b := e (t+1) (pos d S t) (by omega) r (by omega) (by omega)
  rcases (show gap (slot S t)=0 ∨ gap (slot S t)=1 by omega) with g|g
  · simp [length,g,word,b]
  have y := e (t+1) (pos d S t+1) (by omega) r (by omega) (by omega)
  simp [length,g,word,b,y]

theorem near {x : Row} {a i : Int} {t : Nat}
    (w : Wrong x a t i) (l : past (ref a (i-1) t)≤t) :
    ∃ u j, t≤u+past (ref a (i-1) t) ∧ u≤t+future (ref a (i-1) t) ∧
      Wrong x a u j ∧ rank u j<rank t i ∧ rank t i≤rank u j+106 := by
  apply Classical.byContradiction
  intro r
  let d := i-1
  let p := ref a d t
  have cover : Span x d t (t-past p) (t+future p) p := by
    apply band
    intro u j b c f g q
    exact r ⟨u,j,by change t≤u+past p;omega,c,q,by unfold d at f;simpa using f,
      by unfold d at g;simpa using g⟩
  have z : Rated p := profile ⟨p,by unfold p ref;omega⟩
  change past p≤t at l
  apply z x d t (t-past p) (t+future p) t cover (by omega) (by omega) (by simp [slot])
  have g : run x t i=(!bit (↑p+1)) := by
    have q : bit (↑p+1)=bit (a+i-41*↑t) := same (by unfold p ref d;omega)
    rw [q]
    exact (show ∀ b c : Bool, b≠c → b=(!c) by decide) _ _ w
  have f : pos d t t+1=i := by unfold pos d;omega
  simp [word,f,g]

end Rule30.MovingLink.Angle
