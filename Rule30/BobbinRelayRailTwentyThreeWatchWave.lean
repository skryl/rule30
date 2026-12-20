import Rule30.BobbinRelayRailTwentyThreeSwitchWatch

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Watch
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 512

/-!
A window that has stayed correct through time T protects every
later tile. Moving 372 cells farther west takes at least 186 more
ordinary ticks. This applies to arbitrary finite gaps.
-/

def probe (x : Row) (i t : Nat) := seen (frame x t) (0-372*↑i)
def expected (a : Data) (i t : Nat) := code (state (a i) t)
def accurate (x : Row) (a : Data) (i T : Nat) := ∀t≤T, probe x i t=expected a i t

variable {x : Row} {a : Data} {k r i j t T : Nat}

theorem correct (a : Data) (i t : Nat) :
    probe (board 0 a) i t=expected a i t := at_tick (load 0 a) i t

theorem start_ok (k r : Nat) (a : Data) (i : Nat) :
    accurate (Switch.gap k a r) a i (23*k) := by
  intro t h
  rw [←correct]
  funext d
  exact Switch.safe k a r t h _ (by omega)

theorem shields (e : ∀ j≤0,x j=board 0 a j) (u : accurate x a i T) :
    ∀ z : Int,z≤0-372*↑i-171 →
      frame x T z=frame (board 0 a) T z := by
  induction T with
  | zero =>
    intro z h
    rw [Ruler.origin,Ruler.origin,e _ (by omega)]
  | succ T ih =>
    intro z h
    have q := (u (T+1) (by omega)).trans (correct a i (T+1)).symm
    by_cases he : z=0-372*↑i-171
    · have w := congrFun q (0 : Fin 9)
      simpa only [probe,seen,show (0:Fin 9).val=0 by rfl,Int.natCast_zero,Int.sub_zero,he] using w
    by_cases hu : z=0-372*↑i-171-1
    · have w := congrFun q (1 : Fin 9)
      simpa only [probe,seen,show (1:Fin 9).val=1 by rfl,Int.natCast_one,hu] using w
    rw [Ruler.add,Ruler.add]
    apply light_cone
    intro y _ hy
    exact ih (fun v b => u v (by omega)) y (by omega)

theorem extends_to (e : ∀z≤0,x z=board 0 a z) (h : i≤j) (u : accurate x a i T) :
    accurate x a j (T+186*(j-i)) := by
  intro t l
  let d := min T t
  have w := shields (T:=d) (a:=a) (i:=i) e (fun q z => u q (by unfold d at z;omega))
  rw [←correct]
  funext s
  rw [probe,seen,probe,seen,show t=d+(t-d) by unfold d;omega,Ruler.add,Ruler.add]
  apply light_cone
  intro y _ hy
  exact w y (by unfold d at *;omega)

theorem untouched (k r : Nat) (a : Data) : ∀ j≤0,Switch.gap k a r j=board 0 a j := by
  intro j h
  rw [Switch.gap,if_neg (by unfold Switch.start;omega)]

theorem west (u : accurate (Switch.gap k a r) a i T) :
    ∀ z : Int,z≤0-372*↑i-171 →
      frame (Switch.gap k a r) T z=frame (board 0 a) T z :=
  shields (untouched k r a) u

theorem protects (h : i≤j) (u : accurate (Switch.gap k a r) a i T) :
    accurate (Switch.gap k a r) a j (T+186*(j-i)) :=
  extends_to (untouched k r a) h u

structure Arrival (x : Row) (a : Data) (i t : Nat) : Prop where
  hit : alarm (probe x i t)=true
  label : decode (probe x i t)=state (a i) t
  prior : ∀u<t,probe x i u=expected a i u

theorem offset (h : i≤j) (u : accurate (Switch.gap k a r) a i T)
    (e : alarm (probe (Switch.gap k a r) j t)=true) : T+186*(j-i)<t := by
  apply Nat.lt_of_not_le
  intro l
  rw [protects h u t l,expected,quiet] at e
  contradiction

theorem upstream (h : i≤j)
    (e : alarm (probe (Switch.gap k a r) j t)=true) :
    ∃u,23*k<u ∧ u+186*(j-i)≤t ∧ Arrival (Switch.gap k a r) a i u := by
  have l := offset h (start_ok k r a i) e
  let T := t-186*(j-i)
  let test := fun q => decide (probe (Switch.gap k a r) i q≠expected a i q)
  obtain ⟨b,z,w⟩ := Odometer.first_spec test T
  have d : probe (Switch.gap k a r) i (Odometer.first test T)≠expected a i (Odometer.first test T) := by
    intro y
    have v := w (decide_eq_false (fun ne => ne y))
    have g : accurate (Switch.gap k a r) a i T := by
      intro s c
      by_cases f : s=T
      · exact (show s=Odometer.first test T from f.trans v.symm) ▸ y
      simpa [test,Odometer.blank] using z s (by omega)
    have f := offset h g e
    unfold T at f
    omega
  obtain ⟨n,f,m,H,L,P⟩ := depart (start_ok k r a i) d
  exact ⟨n,f,by unfold T at b m;omega,⟨H,L,P⟩⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Watch
