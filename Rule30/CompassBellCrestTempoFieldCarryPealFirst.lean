import Rule30.CompassBellCrestTempoFieldCarryPeal

/-! The first differing physical operand determines the exact
rightmost difference of two entire infinite installations.
Thus every raw tick of the column before its arrival agrees. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Peal
open Pulse (Word)
open Recur

open Routing.Op (LeftEq Pins)
open Two.Feedback.Five

variable {m v : Menu} {k i d n : Nat} {x y : Row}

theorem arm (h : m k≠v k) (g : Loaded m k x) (u : Loaded v k y) :
    x (-1522)≠y (-1522) ∧ Pins x 1521 y := by
  have p := g.covered
  have q := u.covered
  have a (b : Bool) (z : Row) : ∃s,cover b z=push 0 b 1100 s := by
    rw [cover,Recur.load,prepare]
    exact ⟨_,rfl⟩
  obtain ⟨r,t⟩ := a (m k) (Rule30.HiddenTile.Oak.drive.make (Recur.ground m (k+1)))
  obtain ⟨s,l⟩ := a (v k) (Rule30.HiddenTile.Oak.drive.make (Recur.ground v (k+1)))
  rw [t] at p
  rw [l] at q
  have f := divergence h 0 r s
  constructor
  · rw [p _ (by decide),q _ (by decide)]
    exact f.1
  intro j e r
  rw [p _ r,q _ r]
  exact f.2 _ (by omega)

theorem prepend (h : m i=v i)
    (g : Pins (Recur.ground m (i+1)) d (Recur.ground v (i+1))) :
    Pins (Recur.ground m i) (period+d) (Recur.ground v i) := by
  have p := Guarded.supply (stream m) i
  have q := Guarded.supply (stream v) i
  have f := (turn (m i)).preserve g
  rw [(Recur.duration _).2] at f
  rw [stream,h] at p
  rw [h] at f
  intro j l r
  exact (p j r).trans ((f j l r).trans (q j r).symm)

theorem earlier (h : ∀j,i≤j → j<i+n → m j=v j)
    (g : Pins (Recur.ground m (i+n)) d (Recur.ground v (i+n))) :
    Pins (Recur.ground m i) (period*n+d) (Recur.ground v i) := by
  induction n generalizing i with
  | zero => simpa using g
  | succ n ih =>
    rw [show period*(n+1)+d=period+(period*n+d) by unfold period;omega]
    apply prepend (h i (by omega) (by omega))
    rw [show i+(n+1)=i+1+n by omega] at g
    exact ih (fun j l r => h j (by omega) (by omega)) g

def place (k : Nat) : Int := -↑(period*k)-1522
def eta (k : Nat) := period*k-7198

theorem leading (h : ∀i<k,m i=v i) (g : m k≠v k) (s : Bool) :
    Rightmost (Recur.initial m s) (Recur.initial v s) (place k) := by
  have em := (activated m s).1
  have ev := (activated v s).1
  have u := (em.live k).1
  have r := (ev.live k).1
  have d := arm g u r
  have l : Pins (Recur.ground m (0+k)) 1521 (Recur.ground v (0+k)) := by
    rw [Nat.zero_add]
    intro j a b
    rw [←u _ b,←r _ b]
    exact d.2 _ a b
  have f := earlier (fun j _ y => h j (by omega)) l
  have p (j : Int) (a : place k<j) : Recur.initial m s j=Recur.initial v s j := by
    by_cases b : j<0
    · exact (em _ b).trans ((f _ (by unfold place at a;omega) b).trans (ev _ b).symm)
    simp [Recur.initial,Guarded.seed,b]
  refine ⟨?_,p⟩
  intro e
  apply d.1
  apply light_cone
  intro j a _
  by_cases b : place k=j
  · rwa [←b]
  exact p _ (by unfold place at *;omega)

theorem arrival (h : ∀i<k,m i=v i) (g : m k≠v k) (s : Bool) (l : 0<k) :
    FirstAt (Recur.initial m s) (Recur.initial v s) Rule30.HiddenTile.Oak.station (eta k) :=
  (leading h g s).firstAt (by unfold place eta Rule30.HiddenTile.Oak.station period;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Peal
