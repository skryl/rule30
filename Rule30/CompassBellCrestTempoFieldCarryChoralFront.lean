import Rule30.CompassBellCrestTempoFieldCarryChoralLive

/-! Moving the preparation shifts the rightmost discrepancy from
1522 to 16550 sites west of the selector. The new probe sees it
only after the actual marked reply. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
open Pulse (Word)
open Recur


open Rule30.HiddenTile.Fir (view)
open Rule30.HiddenTile.Pine (tone)
open Routing.Op (LeftEq Pins)
open Two.Feedback.Five

variable {x y : Row} {j p : Int} {m v : Menu} {k i d n : Nat} {a b : Bool}

theorem shift (h : Rightmost x y p) (l : p<j-↑n) :
    Rightmost (thread tone j n x) (thread tone j n y) (p-↑n) := by
  induction n generalizing p x y with
  | zero => rw [thread,thread,Int.natCast_zero,Int.sub_zero];exact h
  | succ n ih =>
    rw [thread,thread,show p-↑(n+1)=p-1-↑n by omega]
    exact ih (Peal.inverse h (by omega) _) (by omega)

theorem move (h : Rightmost x y (-1522)) :
    Rightmost (prime x) (prime y) (-16550) := by
  have g : Rightmost (view x 7514) (view y 7514) (-9036) := by
    exact ⟨h.1,fun i l => h.2 (7514+i) (by omega)⟩
  rw [prime,prime]
  have f := shift (j:=0) (n:=7514) g (by decide)
  rw [show (-9036:Int)-↑(7514:Nat)= -16550 by omega] at f
  exact f

theorem different (h : a≠b) (x y : Row) : Rightmost (cover a x) (cover b y) (-16550) := by
  rw [cover,cover,Recur.load,Recur.load,prepare,prepare]
  exact move (Peal.divergence h 0 _ _)

theorem arm (h : m k≠v k) (g : Loaded m k x) (u : Loaded v k y) :
    x (-16550)≠y (-16550) ∧ Pins x 16549 y := by
  have p := g.covered
  have q := u.covered
  have f := different h (Rule30.HiddenTile.Oak.drive.make (ground m (k+1)))
    (Rule30.HiddenTile.Oak.drive.make (ground v (k+1)))
  constructor
  · rw [p _ (by decide),q _ (by decide)]
    exact f.1
  intro j e r
  rw [p _ r,q _ r]
  exact f.2 _ (by omega)

theorem prepend (h : m i=v i)
    (g : Pins (ground m (i+1)) d (ground v (i+1))) :
    Pins (ground m i) (period+d) (ground v i) := by
  have p := Guarded.supply (stream m) i
  have q := Guarded.supply (stream v) i
  have f := (turn (m i)).preserve g
  rw [(duration _).2] at f
  rw [stream,h] at p
  rw [h] at f
  intro j l r
  exact (p j r).trans ((f j l r).trans (q j r).symm)

theorem earlier (h : ∀j,i≤j → j<i+n → m j=v j)
    (g : Pins (ground m (i+n)) d (ground v (i+n))) :
    Pins (ground m i) (period*n+d) (ground v i) := by
  induction n generalizing i with
  | zero => simpa using g
  | succ n ih =>
    rw [show period*(n+1)+d=period+(period*n+d) by unfold period;omega]
    apply prepend (h i (by omega) (by omega))
    rw [show i+(n+1)=i+1+n by omega] at g
    exact ih (fun j l r => h j (by omega) (by omega)) g

def place (k : Nat) : Int := -↑(period*k)-16550
def eta (k : Nat) := period*k+8716

theorem leading (h : ∀i<k,m i=v i) (g : m k≠v k) (s : Bool) :
    Rightmost (initial m s) (initial v s) (place k) := by
  have em := (activated m s).1
  have ev := (activated v s).1
  have u := (em.live k).1
  have r := (ev.live k).1
  have d := arm g u r
  have l : Pins (ground m (0+k)) 16549 (ground v (0+k)) := by
    rw [Nat.zero_add]
    intro j a b
    rw [←u _ b,←r _ b]
    exact d.2 _ a b
  have f := earlier (fun j _ y => h j (by omega)) l
  have p (j : Int) (a : place k<j) : initial m s j=initial v s j := by
    by_cases b : j<0
    · exact (em _ b).trans ((f _ (by unfold place at a;omega) b).trans (ev _ b).symm)
    simp [initial,Guarded.seed,b]
  refine ⟨?_,p⟩
  intro e
  apply d.1
  apply light_cone
  intro j a _
  by_cases b : place k=j
  · rwa [←b]
  exact p _ (by unfold place at *;omega)

theorem arrival (h : ∀i<k,m i=v i) (g : m k≠v k) (s : Bool) :
    FirstAt (initial m s) (initial v s) probe (eta k) :=
  (leading h g s).firstAt (by unfold place eta probe period;omega)



end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
