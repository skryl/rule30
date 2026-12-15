import Rule30.TwoSixValveLearnClock

/-!
Projection of the two-walker scanner. The address map and
current position survive. A new clock starts with a sample
of the current site, without copying a prior word.
-/
namespace Rule30.Two.Six.Valve.Learn
open Ray.Field (Board Calibrated)
open Track (Line)

def pulse (s : Board) (u : Cursor) := clock (Pipe.live s u.prev) u.width u.now

def trial (s : Board) (u : Cursor) (j : Int) (t : Nat) := Pipe.live s j (u.now+t)

def Adjacent (s : Board) (u : Cursor) (a b : Nat) :=
  pulse s u a=true ∧ a<b ∧ pulse s u b=true ∧ ∀ c, a<c → c<b → pulse s u c=false

inductive Pursue (s : Board) (u : Cursor) : Int → Nat → Nat → Int → Prop where
  | found {j : Int} {a b : Nat} :
      Adjacent s u a b → trial s u j b≠trial s u j a → Pursue s u j a b j
  | move {j k : Int} {a b c : Nat} :
      Adjacent s u a b → trial s u j b=trial s u j a →
      Pursue s u (j-1) b c k → Pursue s u j a c k

def add (u : Cursor) (t : Nat) (j : Int) : Cursor :=
  ⟨u.width+1,fun k => if k=u.width then j else u.sites k,
    u.now+t+(u.prev-j).toNat⟩

inductive Scan (s : Board) : Nat → Cursor → Prop where
  | start : Scan s 0 ⟨0,fun _ => 14,0⟩
  | more {n t : Nat} {j : Int} {u : Cursor} :
      Scan s n u → Pursue s u (u.prev-1) 0 t j → Scan s (n+1) (add u t j)

variable {s : Board} {u v : Cursor} {z : Line} {a b c n : Nat} {j k m : Int}

theorem Adjacent.unique (e : Adjacent s u a b) (f : Adjacent s u a c) : b=c := by
  rcases Nat.lt_trichotomy b c with l|l|l
  · exact False.elim (Bool.noConfusion (e.2.2.1.symm.trans (f.2.2.2 _ e.2.1 l)))
  · exact l
  exact False.elim (Bool.noConfusion (f.2.2.1.symm.trans (e.2.2.2 _ f.2.1 l)))

theorem Pursue.unique (e : Pursue s u j a b k) (f : Pursue s u j a c m) :
    b=c ∧ k=m := by
  induction e with
  | found g x =>
    cases f with
    | found r _ => exact ⟨g.unique r,rfl⟩
    | move r y _ => rw [←g.unique r] at y;exact False.elim (x y)
  | move g x _ ih =>
    cases f with
    | found r y => rw [←g.unique r] at y;exact False.elim (y x)
    | move r _ v =>
      rw [←g.unique r] at v
      exact ih v

theorem Scan.unique (e : Scan s n u) (f : Scan s n v) : u=v := by
  induction e generalizing v with
  | start => cases f;rfl
  | more _ y ih =>
    cases f with
    | more a b =>
      obtain rfl := ih a
      obtain ⟨rfl,rfl⟩ := y.unique b
      rfl

theorem consecutive (h : Track.Sound s z) (e : Track.Adjacent s z a b) :
    Adjacent s (project z) a b := by
  have f : pulse s (project z)=Track.ring s z := funext (scanner h)
  unfold Adjacent
  rw [f]
  exact e

theorem pursue (h : Track.Sound s z) (e : Track.Search s z j a b k n) :
    Pursue s (project z) j a b k := by
  induction e with
  | found f g => exact .found (consecutive h f) g
  | move f g _ ih => exact .move (consecutive h f) g ih

theorem discovered (h : Calibrated s) (e : Track.Found s n z) : Scan s n (project z) := by
  induction e with
  | empty => exact .start
  | more f g ih =>
    obtain ⟨_,_,_,y,rfl⟩ := g
    exact .more ih (pursue (f.sound h).1 y)

theorem available (h : Calibrated s) (n : Nat) : ∃ u, Scan s n u := by
  obtain ⟨z,f⟩ := Track.exists_line h n
  exact ⟨_,discovered h f⟩

theorem Scan.tap (h : Calibrated s) (e : Scan s n u) (i : Nat) (l : i<n) :
    u.sites i=s.tap i := by
  obtain ⟨z,f⟩ := Track.exists_line h n
  rw [e.unique (discovered h f)]
  exact f.taps h l

end Rule30.Two.Six.Valve.Learn
