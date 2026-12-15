import Rule30.CompassGrowthCounterRaceShortenFlight

/-!
The ordinary station on the altered trajectory reads the
same first comparison and every intermediate Y-decision
through the shorter Y-zero visit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo.Shorten

variable {p k t i : Nat} {z : Row}

theorem Covers.taps (a : Covers p k z) (l : t≤visit p (2+k)) :
    Chase.taps (run z t)=Chase.taps (run (row p k) t) := by
  unfold Chase.taps
  rw [a _ 4 (by unfold tip ray;omega),a _ 5 (by unfold tip ray;omega),
    a _ 6 (by unfold tip ray;omega),a _ 13 (by unfold tip ray;omega)]

theorem Covers.compare (a : Covers p k z) (l : i≤p) :
    issue (.check (idx p i)) 0 (position p k (Cancel.meet i)) (run z (Cancel.meet i))=
      if i=p then Chase.go .first 157 else Chase.go (.check (idx p (i+1))) 286 := by
  let w := run (row p k) (Cancel.meet i)
  have f := compareRead (plan k) l l
  have g : w 6=decide (i=p) := by
    have h := f.2.2 (w 6)
    have v : Growth.replace w 6 (w 6)=w := by
      funext j
      by_cases q : j=6
      · subst j;rfl
      rw [Growth.replace,if_neg q]
    change step (Growth.replace w 6 (w 6)) 7=w 6 at h
    rw [v] at h
    exact h.symm.trans f.2.1
  have b : (idx p i).val=i := Nat.min_eq_left l
  unfold w row at g
  rw [issue,a.taps (by unfold visit Cancel.meet base;omega),row]
  simp only [Chase.route,Chase.taps,g,f.1,b,decide_eq_true_eq]
  split <;> rfl

theorem Covers.test (a : Covers p k z) (l : 13≤k) (b : i≤p) :
    Mark p k z (Cancel.meet i) (.check (idx p i)) := by
  induction i with
  | zero =>
    rw [Mark,Solo.initial,position,if_pos (by unfold Cancel.meet base launch visit;omega),
      pause _ _ _ _ (by decide) (by change 289≤289;omega),idle]
    rfl
  | succ i ih =>
    have g := a.compare (i:=i) (by omega)
    rw [if_neg (by omega)] at g
    exact (ih (by omega)).next a l g
      (by unfold valid Cancel.meet launch visit base;rw [if_pos (by omega)];exact ⟨rfl,by omega⟩)
      (by unfold Cancel.meet base;omega)

theorem Covers.start (a : Covers p k z) (l : 13≤k) :
    Mark p k z (visit p 2) .first := by
  have g := a.compare (Nat.le_refl _)
  rw [if_pos rfl] at g
  exact (a.test l (Nat.le_refl _)).next a l g
    (by unfold valid Cancel.meet launch visit base;rw [if_pos (by omega)];exact ⟨rfl,by omega⟩) rfl

theorem Covers.order (a : Covers p k z) (b : i≤k) :
    issue (drain p k i).pc 0 (position p k (visit p (2+i))) (run z (visit p (2+i)))=
      if i=k then (if i=0 then Chase.go .bonus 12 else
        if hit (phase i) then Chase.go .stop 12
        else Chase.go (.boot (phase i)) (11*(26-i%13)))
      else if (i+1)%13=0 then Chase.go .upX 1 else Chase.go (.down (phase (i+1))) 11 := by
  rw [←Chase.downOrder (Sum.start p k) b,issue,a.taps (by unfold visit;omega),row,Chase.issue]
  simp only [drain];split <;> rfl

theorem Covers.write (a : Covers p k z) (b : i<k) :
    issue (p:=p) .upX 0 (position p k (visit p (2+i)+1)) (run z (visit p (2+i)+1))=
      ⟨.down (phase 0),10,.credit,0⟩ := by
  have g := (Sum.start p k).stage.zero (i:=2+i) (by unfold Cancel.meet visit;omega) (by omega)
  rw [decide_eq_true (by omega)] at g
  rw [issue,a.taps (by unfold visit;omega),row]
  simp only [Chase.route,Chase.taps,g,if_true]

theorem Covers.down (a : Covers p k z) (l : 13≤k) (b : i≤k) :
    Mark p k z (visit p (2+i)) (drain p k i).pc := by
  induction i with
  | zero => exact a.start l
  | succ i ih =>
    have g := a.order (i:=i) (by omega)
    rw [if_neg (by omega)] at g
    have u := ih (by omega)
    by_cases f : (i+1)%13=0
    · rw [if_pos f] at g
      have v : Mark p k z (visit p (2+i)+1) .upX := u.next a l g
        (by unfold valid launch visit; split <;> simp <;> omega) rfl
      have e : (drain p k (i+1)).pc=.down (phase 0) := by
        simp [drain,show phase (i+1)=phase 0 from Fin.ext f]
      rw [e]
      exact v.next a l (a.write (by omega))
        (by unfold valid launch visit; split <;> simp <;> omega)
        (by unfold visit;omega)
    rw [if_neg f] at g
    have e : (drain p k (i+1)).pc=.down (phase (i+1)) := by simp [drain]
    rw [e]
    exact u.next a l g (by unfold valid launch visit; split <;> simp <;> omega)
      (by unfold visit;omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo.Shorten
