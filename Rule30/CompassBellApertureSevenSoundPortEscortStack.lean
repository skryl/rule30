import Rule30.CompassBellApertureSevenSoundPortEscortChord

/-! Adapt the Glass deck limit to simultaneous installations and their western returns. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort.Deck
open Tide (pivot address command bound)
open ForwardLoom.Glass (Covers)
open Rotor.Front.Pair.Compass.Queue.Flare (Base)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
variable {r : Nat} (q : Deck r)

def stack : Nat → Deck r
  | 0 => q
  | n+1 => (stack n).add (2*n)

theorem step (n : Nat) :
    Covers (q.stack (n+1)).c (q.stack n).c (pivot (q.stack n).c (2*n)+1) :=
  (q.stack n).joined (2*n)

theorem header (n : Nat) : Covers (q.stack n).c q.c q.c.d := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,by intros;rfl⟩
  | succ n ih =>
    apply (q.step n).trans ih
    have := Tide.bound (q.stack n).c (2*n)
    rw [ih.d] at this
    omega

theorem all (n i : Nat) (l : i<n) : Both (q.stack n).c (2*i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : i=n
    · subst i
      exact (q.stack n).both (2*n)
    have h := gap (q.stack n).c (show 2*i+2≤2*n by omega)
    exact keepBoth (q.step n) (by omega) (ih (by omega))

theorem anchored (i n : Nat) (l : i<n) :
    Covers (q.stack n).c (q.stack (i+1)).c (endRay (q.stack (i+1)).c (2*i)-3) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : i=n
    · subst i
      exact ⟨rfl,rfl,rfl,by intros;rfl⟩
    have h := ih (by omega)
    have g := gap (q.stack n).c (show 2*i+2≤2*n by omega)
    rw [endAt (i:=2*i) h (by omega)] at g
    exact (q.step n).trans h (by omega)

theorem descent (i : Nat) : pivot (q.stack i).c (2*i)+1≤q.c.d-↑i := by
  have h := Tide.bound (q.stack i).c (2*i)
  rw [(q.header i).d] at h
  omega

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

theorem retain (i : Nat) (z : Int) (l : endRay (q.stack (i+1)).c (2*i)-3≤z) :
    q.line z=(q.stack (i+1)).c.x z := by
  let m := i+1+(q.c.d-z).toNat
  rw [q.eventual z m (by unfold m;omega)]
  exact (q.anchored i m (by unfold m;omega)).x _ l

private theorem frontier (i : Nat) :
    let c := (q.stack (i+1)).c
    endRay c (2*i)-3≤c.tap i := by
  let c := (q.stack (i+1)).c
  have g : endRay c (2*i)<c.tap i := by rw [endRay]; exact c.decreasing (by unfold address command;omega)
  change endRay c (2*i)-3≤c.tap i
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
    Covers q.full.c (q.stack (i+1)).c (endRay (q.stack (i+1)).c (2*i)-3) :=
  let h := q.header (i+1)
  ⟨h.d.symm,h.P.symm,h.E.symm,q.retain i⟩

theorem every (i : Nat) : Both q.full.c (2*i) :=
  keepBoth (q.frozen i) (Int.le_refl _) (q.all (i+1) i (by omega))

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort.Deck
