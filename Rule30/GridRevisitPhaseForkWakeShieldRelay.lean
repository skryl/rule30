import Rule30.GridRevisitPhaseForkWakeShield

/-!
Each identity relay takes 180 ticks and 246 rays, independently of
the payload. The alarm sightline moves west by 66 sites per relay.
A long enough approach keeps it inside idle material until the
nominal arrival, even when the real signal arrives much later.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Shield
open HiddenFollow.Phase HiddenTile
open Ruler (frame)
open LampStop.Borrow.Toggle (Probe.marker)
open LampStop.Borrow.Toggle
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option exponentiation.threshold 4096

def port (j : Int) (m : Nat) := j-246*↑m
def phase (p m : Nat) := p+24*m
def due (t m : Nat) := t+180*m
def count (t : Nat) := (t+65)/66

def Stock (x : Row) (j : Int) (p n : Nat) := ∀m,m<n →
  Strip x (port j m-246) 246 (Tile.rest.slab (phase p m))

def relay (x : Row) (j : Int) (p n : Nat) : Row := fun i =>
  if i<j then
    let m := (j-1-i).toNat/246
    if m<n then (Tile.rest.slab (phase p m)).testBit (i-(port j m-246)).toNat else false
  else x i

variable {x y : Row} {j i : Int} {p t u n m k s : Nat} {c : Bool}

theorem east (l : j≤i) : relay x j p n i=x i := by rw [relay,if_neg (by omega)]

theorem installed (x : Row) (j : Int) (p n : Nat) : Stock (relay x j p n) j p n := by
  intro m h i l
  have e : (j-1-(port j m-246+↑i)).toNat/246=m := by unfold port;omega
  rw [relay,if_pos (by unfold port;omega)]
  dsimp only
  rw [e,if_pos h,show (port j m-246+↑i-(port j m-246)).toNat=i by omega]

theorem Stock.copy (h : Stock x j p n) (a : ∀i,port j n≤i → y i=x i) : Stock y j p n := by
  intro m l i f
  rw [a _ (by unfold port;omega)]
  exact h m l i f

theorem pass (g : Fetch.Signal x j p (t+34*(8*k)) c)
    (h : Stock x j p n) (l : m≤n) :
    Fetch.Signal x (port j m) (phase p m) (due t m+34*(8*k)) c := by
  induction m with
  | zero => simpa [port,phase,due] using g
  | succ m ih =>
    have z := Tile.send (b:=.rest) verified (ih (by omega)) (h m l)
    have a : Tile.rest.next (out c)=out c := by cases c <;> rfl
    have b : Tile.rest.duration (out c)=180 := by cases c <;> rfl
    unfold Fetch.Signal at *
    rw [a,b,show Tile.rest.width=246 from rfl,show Tile.rest.shift=24 from rfl,
      show port j m-↑(246:Nat)=port j (m+1) by unfold port;omega,
      show phase p m+24=phase p (m+1) by unfold phase;omega,
      show due t m+34*(8*k)+lag c+180=due t (m+1)+34*(8*k)+lag c by unfold due;omega] at z
    exact z

theorem held (g : Fetch.Signal x j p (t+34*(8*k)) c)
    (h : Stock x j p n) (l : m<n) (a : s<due t m) :
    Strip (frame x s) (port j m-246) 246 (Tile.rest.slab (phase p m+s)) :=
  Tile.wait (b:=.rest) (h m l) (fun r e => (pass g h (by omega : m≤n)).1 r (by omega))

theorem idle (g : Fetch.Signal x j p (t+34*(8*k)) c) (h : Stock x j p n)
    (q : Plate x (port j n) (phase p n) false) (b : t≤66*n)
    (a : s<due t n) (e : i=port j n+↑(due t n)-898-↑s) :
    ¬Match (frame x s) i := by
  have z := pass g h (Nat.le_refl n)
  have w := q.wait (t:=s) (fun r l => z.1 r (by omega))
  by_cases f : i+28≤port j n
  · exact plateQuiet w (by omega) f
  let m := (j-i-28).toNat/246
  have d : m<n ∧ port j m-246<i+28 ∧ i+28≤port j m := by
    unfold m port
    unfold port due at *
    omega
  have l : s<due t m := by unfold due port at *;omega
  have r := held g h d.1 l
  apply restQuiet r _ d.2.1 d.2.2
  rw [show port j m-246=port j (m+1) by unfold port;omega,
      show phase p m+s+24=phase p (m+1)+s by unfold phase;omega]
  by_cases u : m+1=n
  · rw [u];exact plateEdge w
  exact restEdge (held g h (by omega : m+1<n) (by unfold due at *;omega))

theorem transmitted (g : Fetch.Signal x j p (t+34*(8*k)) c) (n : Nat) :
    Fetch.Signal (relay x j p n) (port j n) (phase p n) (due t n+34*(8*k)) c :=
  pass (Table.transport g (fun _ l => east l)) (installed _ _ _ _) (Nat.le_refl _)

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Shield
