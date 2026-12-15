import Rule30.CompassGrowthCounterRaceShortenSplice

/-!
Matching the two rightmost columns through the Y terminal
also fixes every moving sample, including the turn.
The head ignores all later reads on this excursion.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo.Shorten

variable {p k t d : Nat} {z : Row}

theorem Covers.stepAt (a : Covers p k z) (l : 13≤k) (t : Nat) :
    next (flight k t) (run z (launch p 2+t))=flight k (t+1) := by
  rw [←Solo.stepAt (Sum.start p k) l]
  apply probe
  intro f
  by_cases q : t≤crossing k
  · apply a
    rw [flight,if_pos q]
    dsimp [site,west,tip,ray,launch,visit]
    unfold crossing distance at q
    omega
  simp only [flight,if_neg q,returnAt,east] at f
  split at f <;> cases f

theorem Covers.track (a : Covers p k z) (l : 13≤k) (t d : Nat) :
    roam (flight k t) (run z (launch p 2+t)) d=flight k (t+d) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [roam,ih,←run_add,Nat.add_assoc,a.stepAt l,Nat.add_assoc]

def position (p k t : Nat) := if t≤launch p 2 then dock else flight k (t-launch p 2)

def valid (p t d : Nat) (q : Chase.Action) :=
  if t<launch p 2 then q=.none ∧ t+d≤launch p 2
  else if t=launch p 2 then q=.credit ∧ 0<d
  else q≠.reset

theorem Covers.follows (a : Covers p k z) (l : 13≤k)
    {q : Chase.Action} (v : valid p t d q) :
    roam (command q (Solo.Shorten.position p k t)) (run z t) d=
      Solo.Shorten.position p k (t+d) := by
  unfold valid at v
  by_cases b : t<launch p 2
  · rw [if_pos b] at v
    rw [Shorten.position,if_pos (by omega),v.1,command,idle,Shorten.position,if_pos v.2]
  rw [if_neg b] at v
  by_cases g : t=launch p 2
  · rw [if_pos g] at v
    have f : arm dock=flight k 0 := by rw [flight,if_pos (Nat.zero_le _),armed]
    rw [Shorten.position,if_pos (by omega),v.1,command,f,g,
      Shorten.position,if_neg (by omega),Nat.add_sub_cancel_left]
    exact a.track l 0 d |>.trans (by rw [Nat.zero_add])
  rw [if_neg g] at v
  have f : command q (flight k (t-launch p 2))=flight k (t-launch p 2) := by
    cases q <;> simp [command,ignored] at *
  rw [Shorten.position,if_neg (by omega),f,Shorten.position,if_neg (by omega)]
  have w := a.track l (t-launch p 2) d
  rw [Nat.add_sub_of_le (by omega),show t-launch p 2+d=t+d-launch p 2 by omega] at w
  exact w

def Mark (p k : Nat) (z : Row) (t : Nat) (pc : Label p) :=
  travel (Solo.initial p) z t=mark pc 0 (position p k t)

theorem Mark.next {pc pc' : Label p} {q : Chase.Action} {v : Nat}
    (f : Mark p k z t pc) (a : Covers p k z) (l : 13≤k)
    (g : issue pc 0 (position p k t) (run z t)=⟨pc',d,q,0⟩)
    (b : valid p t d q) (e : t+d=v) : Mark p k z v pc' := by
  subst v
  rw [Mark,advanceTime,f]
  have w := arrival g
  rw [arrive] at w
  simp only [a.follows l b] at w
  exact w

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo.Shorten
