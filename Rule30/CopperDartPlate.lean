import Rule30.CopperDartFlight

/-! Fit the western strip at the collision without disturbing either rank.
The two adjacent contacts use a different phase-two prefix. -/
namespace Rule30.Copper.Dart
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Queue.Tower.Sentry.Canal
open Duo (active negative)
def stock (g : Nat) : Nat := if g=1 then 0x7ecaf4da else 0x04fc14be
def Ready (x : Row) (d : Int) (g : Nat) (a b : Bool) :=
  (∀i<d+west g,x i=lay d 2 (stock g) i) ∧ Band x (d+west g) (d+east g) a b

variable (c : Ray) (a b : Bool)

def loaded : Row := fun i => if i=0-↑(distance c a) then !b else lane c a i
def plate : Row :=
  let g := distance c a
  stitch (loaded c a b) (fun i => lay (port g) 2 (stock g) (i+↑(flight g)))
    (0-↑g) (flight g)

theorem same (i : Int) (l : 0-↑(distance c a)<i) :
    plate c a b i=lane c a i := by
  rw [plate,Copper.upper _ _ _ _ _ (by omega),loaded,if_neg (by omega)]

theorem original :
    Rightmost (frame (plate c a b) c.period) (plate c a b) 0 ∧
    Rightmost (frame (plate c a b) (c.period+c.period)) (plate c a b)
      (0-↑(distance c a)) :=
  bothRays c a (same c a b)

theorem band : Band (plate c a b) (0-↑(distance c a)) 0 a b := by
  have h := (range c a).1
  refine ⟨?_,?_,?_⟩
  · rw [same c a b _ (by omega),lane,if_neg (by omega),if_pos rfl]
  · rw [plate,Copper.upper _ _ _ _ _ (by omega),loaded,if_pos rfl]
  intro i l u
  rw [same c a b _ l,lane,if_neg (by omega),if_neg (by omega)]

theorem ready :
    let g := distance c a
    Ready (run (plate c a b) (flight g)) (port g) g a b := by
  let g := distance c a
  have p : 0<g := (range c a).1
  refine ⟨?_,crossing (band c a b) p⟩
  intro i l
  change i<port g+west g at l
  have q : i-↑(flight g)<0-↑g := by have := (placement p).2;omega
  have t := Copper.lower (loaded c a b)
    (fun i => lay (port g) 2 (stock g) (i+↑(flight g))) (0-↑g) (flight g) _ q
  simp only [frame,Int.sub_add_cancel] at t
  exact t

variable {x : Row} {d : Int} {g : Nat} {u v : Bool}

theorem station (h : Ready x d g u v) (p : 0<g) : Lower x d 2 := by
  intro i
  rw [h.1 _ (by have := shape p;omega),Queue.Tower.Sentry.Canal.lower]

end Rule30.Copper.Dart
