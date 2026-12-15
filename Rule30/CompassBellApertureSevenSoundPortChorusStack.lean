import Rule30.CompassBellApertureSevenSoundPortChorusPatch

/-! Adapt the Glass deck limit to simultaneous installations of thirty rays. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Chorus.Deck
open ForwardLoom.Glass (Covers)
open Rotor.Front.Pair.Compass.Queue.Flare (Base)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
variable {r : Nat} (q : Deck r)

def stack : Nat → Deck r
  | 0 => q
  | n+1 => (stack n).push n

theorem step (n : Nat) :
    Covers (q.stack (n+1)).c (q.stack n).c (pivot (q.stack n).c n+1) :=
  (q.stack n).cover n

theorem header (n : Nat) : Covers (q.stack n).c q.c q.c.d := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,by intros;rfl⟩
  | succ n ih =>
    apply (q.step n).trans ih
    have := bound (q.stack n).c n
    rw [ih.d] at this
    omega

theorem limit (n : Nat) :
    Base (q.stack (n+1)).c.x (pivot (q.stack (n+1)).c n-29) 47 := by
  rw [stack,(q.stack n).stays n]
  exact base (q.stack n).c n

theorem all (n i : Nat) (l : i<n) : Ready (q.stack n).c i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : i=n
    · subst i
      exact (q.stack n).ready n
    have h := below (q.stack n).c (show i<n by omega)
    exact save (q.step n) (by omega) (ih (by omega))

theorem anchored (i n : Nat) (l : i<n) :
    Covers (q.stack n).c (q.stack (i+1)).c (pivot (q.stack (i+1)).c i-29) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : i=n
    · subst i
      exact ⟨rfl,rfl,rfl,by intros;rfl⟩
    have h := ih (by omega)
    have g := below (q.stack n).c (show i<n by omega)
    rw [point (i:=i) h (by omega)] at g
    exact (q.step n).trans h (by omega)

theorem descent (i : Nat) : pivot (q.stack i).c i+1≤q.c.d-↑i := by
  have h := bound (q.stack i).c i
  rwa [(q.header i).d] at h

theorem stable (n m : Nat) (i : Int) (l : q.c.d-↑n≤i) (h : n≤m) :
    (q.stack m).c.x i=(q.stack n).c.x i := by
  induction m with
  | zero =>
    rw [show n=0 by omega]
  | succ m ih =>
    by_cases e : n=m+1
    · rw [e]
    have := q.descent m
    rw [(q.step m).x _ (by omega),ih (by omega)]

def line : Row := fun z => (q.stack (q.c.d-z).toNat).c.x z

theorem eventual (z : Int) (n : Nat) (l : q.c.d-↑n≤z) :
    q.line z=(q.stack n).c.x z :=
  (q.stable _ _ z (by omega) (by omega)).symm

theorem top (z : Int) (l : q.c.d≤z) : q.line z=q.c.x z :=
  q.eventual z 0 (by omega)

theorem retain (i : Nat) (z : Int) (l : pivot (q.stack (i+1)).c i-29≤z) :
    q.line z=(q.stack (i+1)).c.x z := by
  let m := i+1+(q.c.d-z).toNat
  rw [q.eventual z m (by unfold m;omega)]
  exact (q.anchored i m (by unfold m;omega)).x _ l

private theorem frontier (i : Nat) :
    let c := (q.stack (i+1)).c
    pivot c i-29≤c.tap i := by
  let c := (q.stack (i+1)).c
  have g : pivot c i<c.tap i := c.decreasing (by unfold address command;omega)
  change pivot c i-29≤c.tap i
  omega

def full : Deck r where
  c := {
    x := q.line
    d := q.c.d
    P := q.c.P
    E := q.c.E
    H := by
      intro j l
      rw [Ruler.same (q.top) _ _ l,q.top _ l,q.c.H _ l]
    B := fun i => (q.stack (i+1)).c.distance i
    L := by
      intro i
      have h := q.header (i+1)
      rw [←h.d,←h.P,←Clock.tap,Ruler.same (q.retain i) _ _ (q.frontier i),
        q.retain i _ (q.frontier i)]
      exact ((q.stack (i+1)).c.change i).1
  }
  power := q.power

theorem same : Covers q.full.c q.c q.c.d :=
  ⟨rfl,rfl,rfl,q.top⟩

theorem frozen (i : Nat) :
    Covers q.full.c (q.stack (i+1)).c (pivot (q.stack (i+1)).c i-29) :=
  let h := q.header (i+1)
  ⟨h.d.symm,h.P.symm,h.E.symm,q.retain i⟩

theorem every (i : Nat) : Ready q.full.c i :=
  save (q.frozen i) (Int.le_refl _) (q.all (i+1) i (by omega))

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Chorus.Deck
