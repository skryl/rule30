import Rule30.TwoSixValveScout

/-!
Begin one cell west of the last discovery. At the next pulse a
changed bit commits this site. Equality moves the probe one
position west, taking its new reference on the same pulse.
-/
namespace Rule30.Two.Six.Valve.Scout
open Ray.Field (Board Calibrated)

inductive Search (s : Board) (u : Line) : Int → Nat → Nat → Int → Prop where
  | found {j : Int} {a b : Nat} :
      Adjacent s u a b → Line.read s u j b≠Line.read s u j a → Search s u j a b j
  | move {j k : Int} {a b c : Nat} :
      Adjacent s u a b → Line.read s u j b=Line.read s u j a →
      Search s u (j-1) b c k → Search s u j a c k

variable {s : Board} {u : Line} {a b c : Nat} {j k m : Int}

theorem Search.unique (h : Search s u j a b k) (g : Search s u j a c m) :
    b=c ∧ k=m := by
  induction h with
  | found h x =>
    cases g with
    | found r _ => exact ⟨h.unique r,rfl⟩
    | move r y _ => rw [←h.unique r] at y;exact False.elim (x y)
  | move h x _ ih =>
    cases g with
    | found r y => rw [←h.unique r] at y;exact False.elim (y x)
    | move r _ v =>
      rw [←h.unique r] at v
      exact ih v

theorem Search.arrived (h : Search s u j a b k) : pulse s u b=true := by
  induction h with
  | found h _ => exact h.2.2.1
  | move _ _ _ ih => exact ih

theorem Sound.start (h : Sound s u) : s.tap u.width<u.prev := by
  unfold Line.prev
  split
  next e =>
    rw [e]
    have y := (h.good.rays 0).1
    change (s.after 1).row (s.tap 0)≠s.row (s.tap 0) at y
    by_cases l : s.tap 0<14
    · exact l
    by_cases k : s.tap 0=14
    · rw [k] at y
      exact False.elim (y (((h.good.after 1).high).trans h.good.high.symm))
    exact False.elim (y (((h.good.after 1).empty (s.tap 0) (by omega)).trans
      (h.good.empty (s.tap 0) (by omega)).symm))
  rw [h.sites _ (by omega)]
  exact h.good.rays.earlier (by omega)

theorem Sound.rising (h : Sound s u) (a : Nat) :
    Line.read s u (s.tap u.width) (a+2^u.width)≠Line.read s u (s.tap u.width) a := by
  have t := (h.good.rays.shift u.width (u.now+a)).1
  rw [Nat.one_mul,Nat.add_assoc] at t
  exact t

theorem Sound.quiet (h : Sound s u) (a : Nat) (l : s.tap u.width<j) :
    Line.read s u j (a+2^u.width)=Line.read s u j a := by
  have t := (h.good.rays.shift u.width (u.now+a)).2 j l
  rw [Nat.one_mul,Nat.add_assoc] at t
  exact t

theorem Sound.hunt (h : Sound s u) (n : Nat) (g : pulse s u a=true) :
    Search s u (s.tap u.width+↑n) a (a+2^u.width*(n+1)) (s.tap u.width) := by
  induction n generalizing a with
  | zero =>
    simp only [Int.natCast_zero,Int.add_zero,Nat.zero_add,Nat.mul_one]
    exact .found (h.adjacent g) (h.rising a)
  | succ n ih =>
    have r := h.adjacent g
    have e := ih r.2.2.1
    rw [show a+2^u.width*(n+1+1)=a+2^u.width+2^u.width*(n+1) by
      rw [Nat.mul_succ];omega]
    refine .move r (h.quiet a (by omega)) ?_
    rw [show s.tap u.width+↑(n+1)-1=s.tap u.width+↑n by omega]
    exact e

def gap (s : Board) (u : Line) := (u.prev-s.tap u.width).toNat

theorem Sound.find (h : Sound s u) :
    Search s u (u.prev-1) 0 (2^u.width*gap s u) (s.tap u.width) := by
  have t := h.start
  have e := h.hunt (gap s u-1) (show pulse s u 0=true from rfl)
  rw [show s.tap u.width+↑(gap s u-1)=u.prev-1 by unfold gap;omega,
    Nat.sub_add_cancel (by unfold gap;omega),Nat.zero_add] at e
  exact e

end Rule30.Two.Six.Valve.Scout
