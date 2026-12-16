import Rule30.DoubleRelayBobbinTrackQuietSpareFlightEdit

/-! Even the active eastern rail can be erased in one cell, despite
its arbitrary tail. The same first-hit time survives two arbitrarily
separated positive interventions. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare.Race
open Watched.Control.Seven.Edge.Shore (stripe Fixed)
set_option Elab.async false

def FirstAt (y : Nat → Row) (t : Nat) := test y t ∧ ∀s<t,¬test y s
def eastEdit (x : Row) (m i : Nat) (d : Bool) :=
  splice x i (run (write (run x (2*i)) (R (m-i)) d))

variable {x : Row} {m : Nat} {b c : Bool}

theorem Flight.toggle (h : Flight x m true c) (p : 0<m) (v : Bool) :
    seen (write x (R m) v) ↔ v=true := by
  have a : Fixed (write x (R m) v) (L m) := by
    intro i l
    rw [write,if_neg (by unfold L R at *;omega)]
    exact h.lower _ l
  have f (i : Int) (g : L m<i) (u : i<R m) : write x (R m) v i=false := by
    rw [write,if_neg (by omega),h.gap _ g u]
  cases v
  · have d := absent (n:=m) a (fun i l u => by
      rcases (show i<R m ∨ i=R m by unfold R;omega) with r|rfl
      · exact f i l r
      simp [write])
    refine iff_of_false ?_ (by decide)
    rintro ⟨s,k,q⟩
    rw [d,decide_eq_true_eq] at k
    rw [d,decide_eq_true (by omega)] at q
    contradiction
  have e : Across (write x (R m) true) m m :=
    ⟨by omega,a,f,by unfold R;simp [write]⟩
  exact iff_of_true ⟨_,(e.equal p).2⟩ rfl

theorem east_edit (h : Flight x m true c) (i : Nat) (l : i<m) (d : Bool) :
    alarm (eastEdit x m i d) ↔ d=true := by
  rw [eastEdit,h.splice_iff _ l]
  exact (h.reach i l).toggle (by omega) d

theorem Flight.splice_first (h : Flight x m b c) {y : Nat → Row} {t : Nat} (i : Nat)
    (l : i<m) (f : FirstAt y t) : FirstAt (splice x i y) (2*i+t) := by
  have cor (s : Nat) (a : 2*i≤s) : Race.test (splice x i y) s ↔ Race.test y (s-2*i) := by
    rw [Race.test,Race.test,splice,splice,if_neg (by omega),if_neg (by omega),
      show s+1-2*i=s-2*i+1 by omega]
  refine ⟨(cor _ (by omega)).mpr (by rw [Nat.add_sub_cancel_left];exact f.1),?_⟩
  intro s w q
  by_cases p : 2*i≤s
  · exact f.2 _ (by omega) ((cor s p).mp q)
  have d := q.1
  rw [splice,if_pos (by omega),h.ground _ (by omega)] at d
  contradiction

theorem separated_first (h : Flight x m b false) (i j : Nat) (l : i+j<m) :
    FirstAt (experiment x m i j true true) (2*m+1) := by
  let y := write (run x (2*i)) (L (m-i)) true
  have g : Flight y (m-i) true false := (h.reach i (by omega)).leftWrite (by omega) true
  have u := (g.reach j (by omega)).rightWrite (by omega) true
  have f := (u.high.first (by omega) (Or.inl rfl)).1
  rw [show 2*m+1=2*i+(2*j+(2*(m-i-j)+1)) by omega]
  exact h.splice_first i (by omega) (g.splice_first j (by omega) f)

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare.Race
