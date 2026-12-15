import Rule30.CompassBellApertureSevenSoundPrefix

/-! At any common time, even the part strictly above the
selected moving ray remembers the neutral prefix and active body.
This includes prefixes assigned different reference phases. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Later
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
  exact cancel (Nat.two_pow_pos _) z

private theorem above (p n r e t : Nat) (i : Int)
    (h : ref.tap (count p n)<i) :
    Ruler.frame (placement p n r e).physical t (i-ref.tap (count p n)+ray p n)=
    Ruler.frame (ref.row (turn p n r+e)) t i := by
  let q := placement p n r e
  let j := i-ref.tap (count p n)+ray p n
  have a : q.ray=ray p n := rfl
  have g := q.trace t j (by rw [a];unfold j;omega)
  have v : q.shift=ref.tap (count p n)-ray p n := by
    change (Focus.age ref (turn p n r)).tap (count p n)-q.ray=_
    rw [Focus.location,a]
  rw [v,show j+(ref.tap (count p n)-ray p n)=i by unfold j;omega] at g
  have b : q.ref.row q.entry=ref.row (turn p n r+e) := Focus.aged ref _ _
  rw [b] at g
  exact g

variable {xs ys : Bits} {n t : Nat} {b c : Bool}

theorem readback (l : xs.length=ys.length)
    (h : ∀j>ray xs.length n,Ruler.frame (physical xs n b) t j=Ruler.frame (physical ys n c) t j) :
    xs=ys ∧ b=c := by
  apply recovered n l
  apply matching (t:=t) ref
  intro i hi
  have a := above xs.length n (dial xs n) (Tide.entry xs n b) t i hi
  have g := above xs.length n (dial ys n) (Tide.entry ys n c) t i hi
  rw [value,value,←l,←a,←g]
  have e := h (i-ref.tap (count xs.length n)+ray xs.length n) (by omega)
  unfold physical input at e
  rw [←l] at e
  exact e

theorem recognize (l : xs.length=ys.length)
    (h : run (code.row (Tide.raw xs n b)) t=run (code.row (Tide.raw ys n c)) t) :
    xs=ys ∧ b=c := by
  rw [encoded,encoded] at h
  apply readback (t:=t) l
  intro i _
  rw [Ruler.frame,Ruler.frame,h]

end Rule30.Watched.Control.Seven.Edge.Sound.Later
