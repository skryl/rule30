import Rule30.PentaTollSwiftWakeCountStep

/-!
Number each five-tick turn from the first stored literal pair.
The state plus the number of turns is invariant modulo four.
A single change to the upper bit permanently shifts this residue
by two. A block of four successive gates emits precisely one zero.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder.Count
open Carrier
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {x : Nat → Row} {t : Nat}

theorem Step.decrease (g : Step x t) : reg x (t+5)=(reg x t+3)%4 := g.2.2.2.2.2.2.2.2.2.2.1

theorem Step.empty (g : Step x t) : x (t+3) 117=true ↔ reg x (t+5)=0 := g.2.2.2.2.2.2.2.2.2.2.2

theorem bound (x : Nat → Row) (t : Nat) : reg x t<4 :=
  (show ∀ a b : Bool,value a b<4 by decide) _ _

theorem invariant (b c : Bool) (m : Nat) :
    (reg (ray (input b c)) (beat m)+m)%4=value b c := by
  induction m with
  | zero =>
    rw [show beat 0=610 by rfl,initial]
    cases b <;> cases c <;> decide
  | succ m ih =>
    rw [show beat (m+1)=beat m+5 by unfold beat;omega,(ordinary b c m).decrease]
    omega

theorem toggled (b c f : Bool) (m s : Nat) (l : 610<s) (p : s≤beat m) :
    (reg (path b c (test s f)) (beat m)+m)%4=value b (c ^^ f) := by
  have g := invariant b c m
  rw [reg] at g
  rw [reg,west _ _ _ _ 91 (by decide),changed _ _ _ _ l p]
  have lift (a h : Bool) (d : (value a h+m)%4=value b c) :
      (value a (h ^^ f)+m)%4=value b (c ^^ f) := by
    cases f
    · simpa using d
    cases a <;> cases h <;> cases b <;> cases c <;> simp [value,Bool.toNat] at d ⊢ <;> omega
  exact lift _ _ g

def cycle (n k : Nat) := 27+8*n+k
def first (n : Nat) := 748+40*n
def hit (n k : Nat) := first n+5*k

theorem stamp (n k : Nat) : beat (cycle n k)+3=hit n k ∧
    hit n k=offset n+100+5*k ∧ first n+15=date n := by
  unfold beat cycle hit first offset date;omega

theorem zero (n k s : Nat) (b c f : Bool) (u : k<4) (l : 610<s) (v : s+3<first n) :
    path b c (test s f) (hit n k) 117=true ↔ k=value b (c ^^ f) := by
  have p : s<beat (cycle n k) := by unfold first beat cycle at *;omega
  have g := toggled b c f (cycle n k+1) s l (by unfold beat at *;omega)
  rw [show beat (cycle n k+1)=beat (cycle n k)+5 by unfold beat;omega] at g
  have h := bound (path b c (test s f)) (beat (cycle n k)+5)
  rw [←(stamp n k).1,(turn b c f _ _ l p).empty]
  unfold cycle at *
  omega

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder.Count
