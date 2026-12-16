import Rule30.QueueVetoUniformResult

/-! Backward synthesis using fixed two-cell drives. No previous
knowledge of any gate output is needed to construct these rows. -/
namespace Rule30.QueueVeto.Frontier.Uniform
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition
open HiddenTile (Strip)
open HiddenTile.Restart (under realized)

def back (x y : Row) (r : Int) (t p : Nat) : Row := fun i =>
  if i<r then under (fun _ => p) (r+↑t) t (fun j => y (j-↑t)) i else x i

theorem east (x y : Row) (r : Int) (t p : Nat) (i : Int) (h : r≤i) :
    back x y r t p i=x i := by rw [back,if_neg (by omega)]

theorem reverse {x : Row} {r : Int} {t p : Nat}
    (h : ∀ u<t, Strip (frame x u) r 2 p) (y : Row) (i : Int) (l : i<r) :
    frame (back x y r t p) t i=y i := by
  have q : ∀ k<r+↑t, run (back x y r t p) (0+t) k=(fun j => y (j-↑t)) k := by
    apply realized (c:=fun _ => p)
    · intro j e
      rw [run,back,if_pos (by omega)]
    intro u a j d
    rw [Nat.zero_add,show r+↑t-↑t-↑(0:Nat)=r by omega,
      Ruler.same (east x y r t p) _ _ (by omega)]
    exact h u a j d
  rw [Nat.zero_add] at q
  rw [frame,q _ (by omega)]
  simp

def blank : Row := fun _ => false
def stock (n : Nat) := Coupler.install (cut n-31) true
def corridor (n : Nat) := back blank (stock n) (cut n) (flight n) 0
def barrier (n : Nat) := back high (corridor n) 0 1 3

theorem low (n : Nat) (i : Int) (l : cut n≤i) : corridor n i=false := east _ _ _ _ _ i l

theorem due (n : Nat) (i : Int) (l : i<cut n) :
    frame (corridor n) (flight n) i=stock n i := by
  apply reverse _ _ _ l
  intro t a k _
  clear a
  have e : frame blank t=blank := by
    induction t with
    | zero => exact Ruler.origin _
    | succ t ih => funext i;rw [HiddenTile.advance,ih];rfl
  rw [e,Nat.zero_testBit]
  rfl

theorem fromWest (n : Nat) (i : Int) (l : i<0) :
    frame (barrier n) 1 i=corridor n i := by
  apply reverse _ _ _ l
  intro t a k b
  rw [show t=0 by omega,Ruler.origin]
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> rfl

theorem guardHigh (n : Nat) : barrier n (-1)=true := by
  have a := fromWest n (-1) (by omega)
  have e : cut n≤ -1 := by
    have p : 0<half n := Nat.two_pow_pos _
    unfold cut flight
    omega
  have h : barrier n (-1+1)=true := east _ _ _ _ _ _ (by omega)
  rw [low n _ e,HiddenTile.advance,Ruler.origin,h,localRule] at a
  simpa using a

end Rule30.QueueVeto.Frontier.Uniform
