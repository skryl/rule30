import Rule30.CompassGrowthCounterRaceBridgeInvariant

/-!
Transitions during both Y read speeds. The faster read head
takes each positive sample and the next-tick credit with it.
The right pebble is finally left at the last raw Y zero.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge

variable {p : Int} {x i q r : Nat} {z : Row}

theorem paired_step (a : Valid p x q r z) (l : i<x) :
    Follows .start (home p) (run z (turn i)) .pair (home p) 1 :=
  ⟨.stay,by simp [issue,route,home,a.first i (by omega),show i≠x by omega],rfl⟩

theorem next_pair (a : Valid p x q r z) (l : i<x) :
    Follows .pair (home p) (run z (turn i+1)) .start (home p) 857 :=
  ⟨.stay,by simp [issue,route,home,a.paid i l],staying ..⟩

theorem first_debit (a : Valid p x q r z) :
    Follows .start (home p) (run z (turn x)) .last (tracked p 0) 1 :=
  ⟨.stay,by simp [issue,route,home,a.first x (by omega)],start _⟩

theorem take (a : Valid p x q r z) (l : i<q) :
    Follows (spend q i).pc (tracked p i) (run z (visit x i+1)) .pay (writing p i) 1 := by
  refine ⟨.carry true,?_,carried true p (286*i) 1⟩
  have b := a.debit i (by omega)
  rw [decide_eq_false (by omega)] at b
  unfold spend issue
  dsimp only
  split <;> simp only [route,site_eq,b,Bool.false_eq_true,if_false]

theorem put (a : Valid p x q r z) (l : i<q) :
    Follows .pay (writing p i) (run z (visit x i+1+1)) .collect (tracked p (i+1)) 285 := by
  refine ⟨.carry true,by simp [issue,route,next_site,a.credit i l],?_⟩
  rw [writing,tracked,carried,show 286*i+1+285=286*(i+1) by omega]

theorem empty (a : Valid p x 0 r z) :
    Follows .last (tracked p 0) (run z (visit x 0+1)) .stop (home p) 1 := by
  refine ⟨.stay,by simp [issue,route,site_eq,a.debit 0 (by omega)],?_⟩
  rw [staying,start]

theorem emptyAfter (a : Valid p x q r z) (l : 0<q) :
    Follows (spend q q).pc (tracked p q) (run z (visit x q+1)) (.back false)
      (reading false (goal true p q) q 0) 1 := by
  refine ⟨.stay,?_,?_⟩
  · simp [spend,issue,route,site_eq,a.debit q (by omega),Nat.ne_of_gt l]
  rw [staying,tracked]
  exact reverse true _ _

theorem firstStep (a : Valid p x q r z) (l : i≤x) :
    Advances (down x (x+q) i) (home p) (run z (turn i)) := by
  unfold Advances
  by_cases e : i=x
  · subst i
    rw [emptyX,Nat.add_sub_cancel_left]
    refine ⟨1,tracked p 0,first_debit a,?_,?_⟩
    · rw [←run_add]
      exact .spend a (Nat.zero_le _)
    intro u h
    rw [←run_add]
    exact a.quiet (by unfold launch;omega)
  have h : i<x := by omega
  rw [nextX h]
  refine ⟨1,home p,paired_step a h,?_,?_⟩
  · rw [←run_add];exact .pair a h
  intro u b
  rw [←run_add]
  exact a.quiet (by unfold launch turn;omega)

theorem pairStep (a : Valid p x q r z) (l : i<x) :
    Advances (paired x (x+q) i) (home p) (run z (turn i+1)) := by
  rw [Advances,nextY _ (by omega : i<x+q)]
  refine ⟨857,home p,next_pair a l,?_,?_⟩
  · rw [←run_add,show turn i+1+857=turn (i+1) by unfold turn;omega]
    exact .down a (by omega)
  intro u b
  rw [←run_add]
  exact a.quiet (by unfold launch turn;omega)

theorem spendStep (a : Valid p x q r z) (l : i≤q) :
    Advances (spend q i) (tracked p i) (run z (visit x i+1)) := by
  unfold Advances
  by_cases e : i=q
  · subst i
    by_cases h : q=0
    · subst q
      rw [tie]
      refine ⟨1,home p,empty a,?_,?_⟩
      · rw [←run_add];exact .stop a.tie
      intro u b
      rw [←run_add]
      exact a.quiet (by unfold launch visit;omega)
    have g := Nat.pos_of_ne_zero h
    rw [enough g]
    exact ⟨1,_,emptyAfter a g,.back (by omega) (later (later (a.never g) _) _),
      fun u _ b => later (a.never g) _ ⟨u,b⟩⟩
  have h : i<q := by omega
  rw [takeUnit h]
  refine ⟨1,_,take a h,?_,?_⟩
  · rw [←run_add];exact .grant a h
  exact fun u _ b => later (a.never (by omega)) _ ⟨u,b⟩

theorem grantStep (a : Valid p x q r z) (l : i<q) :
    Advances (grant q i) (writing p i) (run z (visit x i+1+1)) := by
  rw [Advances,paid]
  refine ⟨285,_,put a l,?_,?_⟩
  · rw [←run_add,show visit x i+1+1+285=visit x (i+1)+1 by unfold visit;omega]
    exact .spend a (by omega)
  exact fun u _ b => later (a.never (by omega)) _ ⟨u,b⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
