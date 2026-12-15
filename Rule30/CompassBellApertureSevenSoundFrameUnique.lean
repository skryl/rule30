import Rule30.CompassBellApertureSevenSoundFrameSim

/-! At any common time, even the part strictly above the
selected moving ray remembers the neutral prefix and active body.
The same calibration applies to all of them. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Frame
open Rotor.Front.Pair.Compass.Queue
open Flare
open SparseTag

private theorem advance {x y : Row} {t : Nat} {a : Int}
    (h : ∀j>a,Ruler.frame x t j=Ruler.frame y t j) (u : Nat) (l : t≤u) :
    ∀j>a,Ruler.frame x u j=Ruler.frame y u j := by
  rw [←Nat.add_sub_of_le l,Ruler.add,Ruler.add y t]
  have g : ∀j≥a+1,Ruler.frame x t j=Ruler.frame y t j := fun j v => h j (by omega)
  exact fun j v => Ruler.same g _ j (by omega)

private theorem matching (c : Fast.Clock) {u v j t : Nat}
    (a : ∀i>c.tap j,Ruler.frame (c.row u) t i=Ruler.frame (c.row v) t i) :
    u%2^j=v%2^j := by
  have y := advance a (c.P*t) (Nat.le_mul_of_pos_left _ c.positive)
  have z : (u+t)%2^j=(v+t)%2^j := by
    rw [←c.residue,c.band,c.add,c.add v]
    exact fun i l _ => y i l
  rw [Nat.add_comm u,Nat.add_comm v] at z
  exact Later.cancel (Nat.two_pow_pos _) z

def baseClock (p n : Nat) := ForwardLoom.Lens.stretch (reference p n).ref 433 0

private theorem above (p n e a t : Nat) (i : Int)
    (h : (baseClock p n).tap (Later.count p n)<i) :
    let c := baseClock p n
    let j := i-c.tap (Later.count p n)+bare p n
    Ruler.frame (Ruler.frame (board p n e).physical (period*a)) t j=
    Ruler.frame (c.row (e+a)) t i := by
  intro c j
  let q := board p n e
  have b : q.ray=bare p n := by
    rw [←aligned p n e]
    exact q.selected.symm
  have g : q.ref.tap q.k=c.tap (Later.count p n) := (ForwardLoom.Lens.tap _ _ _ _).symm
  have m : q.shift=c.tap (Later.count p n)-bare p n := by rw [Shell.Feed.shift,b,g]
  have z := q.trace (period*a+t) j (by rw [b];unfold j c;omega)
  rw [m,show j+(c.tap (Later.count p n)-bare p n)=i by unfold j;omega,
    Ruler.add,Ruler.add] at z
  have s : q.ref.row q.entry=c.row e := (ForwardLoom.Lens.row _ _ _ _).symm
  rw [s] at z
  rw [c.add]
  exact z

theorem aboveRay (xs : Bits) (n : Nat) (b : Bool) (t : Nat) (i : Int)
    (h : (baseClock xs.length n).tap (Later.count xs.length n)<i) :
    let c := baseClock xs.length n
    let j := i-c.tap (Later.count xs.length n)+bare xs.length n
    Ruler.frame (physical xs n b) t j=Ruler.frame (c.row (Tide.entry xs n b)) t i := by
  rw [physical,advancing,split]
  exact above _ _ _ _ _ _ h

variable {xs ys : Bits} {n t : Nat} {b c : Bool}

theorem readback (l : xs.length=ys.length)
    (h : ∀j>bare xs.length n,Ruler.frame (physical xs n b) t j=Ruler.frame (physical ys n c) t j) :
    xs=ys ∧ b=c := by
  have z : Tide.entry xs n b%2^Later.count xs.length n=Tide.entry ys n c%2^Later.count xs.length n := by
    apply matching (t:=t) (baseClock xs.length n)
    intro i hi
    have u := aboveRay xs n b t i hi
    have v := aboveRay ys n c t i (by rw [←l];exact hi)
    dsimp only at u v
    rw [←l] at v
    rw [←u,←v]
    exact h _ (by omega)
  rw [Nat.mod_eq_of_lt (Later.short xs n b),l,Nat.mod_eq_of_lt (Later.short ys n c)] at z
  have f : Tide.raw xs n b=Tide.raw ys n c := by
    apply (Fast.comparison 0 _ _).mp
    unfold Tide.entry at z
    rw [z]
  have g := Tide.source xs n b
  rw [f,Tide.source] at g
  exact ⟨by rw [←Tide.recover xs n b,f,Tide.recover],Bool.eq_iff_iff.mpr g.symm⟩

theorem recognize (l : xs.length=ys.length)
    (h : run (code.row (Tide.raw xs n b)) t=run (code.row (Tide.raw ys n c)) t) :
    xs=ys ∧ b=c := by
  rw [encoded,encoded] at h
  apply readback (t:=t) l
  intro i _
  rw [Ruler.frame,Ruler.frame,h]

end Rule30.Watched.Control.Seven.Edge.Sound.Frame
