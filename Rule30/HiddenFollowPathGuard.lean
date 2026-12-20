import Rule30.GridRevisitPhaseDelayWave

/-!
A stationary observer can watch an arbitrary list of the two ordinary
phase-34 commands. Even when the pulse is already inside a plate, a
point sufficiently far west still sees exactly the idle plate. Reuse
the six command certificates to verify this stronger geometric fact.
-/
namespace Rule30.HiddenFollow.Phase.Path
open HiddenTile
open HiddenTile.Fir (view)
open TagRelay.Sixteen
open Plan.Packed (update)
open Packet (Has)
open Ruler (frame)
open Bridge (Arrival)

def guard (b : Bool) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_,_ => true
  | r+1,p,n,a,c =>
    decide (r+1-144≤n) && Packet.agree (r+1-144) a (body b p) &&
      guard b r (p+1) (n-2+(c &&& 7)) (update 1 a) (c >>> 67)

set_option maxRecDepth 24000
set_option maxHeartbeats 200000000
set_option Elab.async false

theorem passed (s : State) (b : Bool) :
    guard b (s.cost b) s.phase (span b+s.width) (seed s b) (chart s b)=true := by
  cases s <;> cases b <;> decide +kernel

variable {x y : Row} {j : Int} {b : Bool} {s : State}
variable {n a m c r t p q z w : Nat}

theorem shorter
    (u : Ending.check w z r n a m c=true) (v : guard b r p n a c=true)
    (l : t+144<r) :
    Ending.check (r-t-144) (body b (p+t)) t n a m c=true := by
  induction r generalizing n a m p t c with
  | zero => omega
  | succ r ih =>
    rw [Ending.check,Bool.and_eq_true] at u
    rw [guard,Bool.and_eq_true,Bool.and_eq_true] at v
    cases t with
    | zero => rw [Ending.check,Nat.sub_zero,Nat.add_zero,Bool.and_eq_true];exact v.1
    | succ t =>
      rw [Ending.check,Bool.and_eq_true,show r+1-(t+1)=r-t by omega,
        show p+(t+1)=p+1+t by omega]
      exact ⟨u.1,ih u.2 v.2 (by omega)⟩

theorem protected_cells (h : Ending.Prefix x n a m)
    (u : Ending.check w z r n a m c=true) (v : guard b r p n a c=true)
    (l : q+t+144<r) :
    frame x t q=(body b (p+t)).testBit q := by
  have e := (h.advance (shorter u v (t:=t) (by omega))).1 q (by omega)
  rw [Int.zero_add] at e
  exact e.symm

theorem insulated (h : s.On x j) (g : Strip x (j-↑(span b)) (span b) (body b s.phase))
    (l : q+t+144<s.cost b) :
    frame x t (j-↑(span b)+↑q)=(body b (s.phase+t)).testBit q := by
  let k := j-↑(span b)
  have r : Has (view x k) 0 (span b) (body b s.phase) := by
    intro i a
    rw [view,Int.zero_add]
    exact (g i a).symm
  have f : Has (view x k) (0+↑(span b)) s.width s.code := by
    intro i a
    rw [view,show k+(0+↑(span b)+↑i)=j+↑i by unfold k;omega]
    exact (h i a).symm
  have w := verified s b
  rw [accepts,Bool.and_eq_true] at w
  have e := protected_cells (Ending.begin (r.append f)) w.2 (passed s b) l
  rwa [Tap.plane,view] at e

theorem protected_plate (h : Arrival x j p s r)
    (g : Strip x (j-↑(span b)) (span b) (body b p))
    (u : q<span b) (l : q+t+144<r+s.cost b) :
    frame x t (j-↑(span b)+↑q)=(body b (p+t)).testBit q := by
  have a : Cold x j p [b] := ⟨g,trivial⟩
  by_cases e : t≤r
  · exact (a.wait (t:=t) (fun i k => h.1 i (by omega))).1 q u
  have k := (a.wait h.1).rephase h.2.2
  have y := insulated h.2.1 k.1 (q:=q) (t:=t-r) (by omega)
  rw [←Ruler.add,Nat.add_sub_of_le (by omega),body,
    show (s.phase+(t-r))%34=(p+t)%34 by have := h.2.2;omega] at y
  exact y

end Rule30.HiddenFollow.Phase.Path
