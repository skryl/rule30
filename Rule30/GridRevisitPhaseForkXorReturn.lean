import Rule30.GridRevisitPhaseForkXorGuard
import Rule30.LampStopOctaveTimeoutCycle

/-!
The same physical instruction recurs on the same ray. With a final
request anywhere on the eastern side, any finite collection of the
register stages repeats together. A single live-cell write survives
every guaranteed return, with the same stored XOR operand. The period
is an upper bound. There can be other valid occurrences between visits.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Xor
open HiddenFollow HiddenFollow.Phase HiddenTile
open Pair (Bits)
open Ruler (frame)
open Relay (put)
open Fetch (Stock Idle)
open LampStop.Octave

def Clock (x : Row) (j : Int) (p : Nat) := ∀t,Border (frame x t) j (p+t)
def bound (m : Nat) := home 0 (m+1)
def interval (m n : Nat) := (bound m-(ray n-5511)).toNat
def cycleTime (m n : Nat) := Timeout.period (interval m n)

variable {x y : Row} {j r : Int} {d b : Bool} {q w f : Bits} {k m n p t : Nat}

private theorem edge {v : List Tile} (h : Stock x j p v) (l : v≠[]) :
    Border x (j-↑(width v)) (p+shift v) := by
  induction v generalizing j p with
  | nil => contradiction
  | cons b v ih =>
    rw [width,shift,show j-↑(b.width+width v:Nat)=j-↑b.width-↑(width v) by omega,←Nat.add_assoc]
    obtain ⟨a,u⟩ := Fetch.stock_cons.mp h
    by_cases e : v=[]
    · subst v
      have s : 2≤b.width := by cases b <;> decide
      simp only [width,shift,Int.natCast_zero,Int.sub_zero,Nat.add_zero]
      exact ⟨_,fun i l => a i (by omega),(b.parts p).2.1⟩
    exact ih u e

private theorem top {a : Bool}
    (h : Stock x (j+12226) p (path a)) : Border x j p := by
  have e := edge h (by cases a <;> decide)
  rw [(dimensions a).1,(dimensions a).2,show j+12226-↑(12226:Nat)=j by omega] at e
  exact e.rephase (by omega)

theorem stock_clock (w f : Bits) (h : ∀i,m≤i → q i=false) :
    Clock (machine q w f) (bound m) 4 := by
  have z (t i : Nat) (l : m+1≤i) : Stock (frame (machine q w f) t)
      (home 0 i+12226) (4+t) (path (w i)) := by
    induction t generalizing i with
    | zero =>
      have u := (loaded 0 (stock f) q w).2 i
      rw [prev,if_neg (by omega),h _ (by omega),idle] at u
      rw [Ruler.origin,Stock,(dimensions (w i)).1,
        show home 0 i+12226-↑(12226:Nat)=home 0 i by omega]
      exact u
    | succ t ih =>
      have u := top (ih (i+1) (by omega))
      rw [show home 0 (i+1)=home 0 i+12226 by unfold home;omega] at u
      have a : Idle (frame (machine q w f) t) (home 0 i+12226) (4+t) 1 := by
        intro k b'
        rw [show k=0 by omega,Ruler.origin,Nat.add_zero]
        exact u
      have e := ((ih i l).wait a).1
      rw [←Ruler.add,Nat.add_assoc] at e
      exact e
  intro t
  exact top (z t (m+1) (by omega))

theorem Clock.later (h : Clock x j p) (t : Nat) : Clock (frame x t) j (p+t) := by
  intro i
  rw [←Ruler.add,Nat.add_assoc]
  exact h _

theorem Clock.write (h : Clock x j p) (b : Bool) (l : r<j) :
    Clock (put x r b) j p := by
  have y' : ∀i,j≤i → put x r b i=x i := fun i g => by rw [put,if_neg (by omega)]
  intro t
  obtain ⟨a,u,z⟩ := h t
  refine ⟨a,?_,z⟩
  intro i g
  rw [Ruler.same y' _ _ (by omega)]
  exact u i g

theorem Clock.repeat (h : Clock x (bound m) p) (l : k≤n) (t a : Nat) :
    Region (frame x t) (frame x (t+cycleTime m n*a)) (ray k) := by
  intro i low high
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    refine ih.trans (Timeout.shift (n:=interval m n) (fun u _ => h u) i ?_ ?_).symm
    · unfold interval
      unfold ray at low ⊢
      omega
    unfold bound home
    unfold ray at high
    omega

theorem returns (w f : Bits) (h : Delay.Latch.First q k) (u : ∀i,m≤i → q i=false)
    (r : Nat) (l : r≤n) (a : Nat) :
    Guard (frame (machine q w f) (time k (w k) f r+cycleTime m n*a)) (ray r)
      (value (w k) f r) (f r) :=
  (first_guard w f h r).locality ((stock_clock w f u).repeat l _ a)

theorem persistent (w f : Bits) (h : Delay.Latch.First q k) (u : ∀i,m≤i → q i=false)
    (r : Nat) (l : r≤n) (a c : Nat) (b : Bool) :
    let y := put (frame (machine q w f) (time k (w k) f r+cycleTime m n*a)) (ray r+519) b
    Guard (frame y (cycleTime m n*c)) (ray r) b (f r) := by
  dsimp only
  have z := (returns w f h u r l a).write b
  have cl := ((stock_clock w f u).later (time k (w k) f r+cycleTime m n*a)).write
    (r:=ray r+519) b (by unfold ray bound home;omega)
  have e := cl.repeat l 0 c
  rw [Ruler.origin,Nat.zero_add] at e
  exact z.locality e

end Rule30.Grid.Revisit.PhaseCounter.Fork.Xor
