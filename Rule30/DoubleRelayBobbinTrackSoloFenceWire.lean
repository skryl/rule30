import Rule30.DoubleRelayBobbinTrackSoloFenceJob

/-! A light-speed wire retains an editable difference despite arbitrary eastern traffic and intermediate reversals. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false

namespace Wire

/-- During the flight only one site per tick must be low.
Each hop may reverse the polarity. -/
def Open (x : Row) (a : Int) (k : Nat) := ∀j<k,run x j (a-↑j-1)=false

variable {x y : Row} {a : Int} {k : Nat}

/-- Arbitrary eastern changes are allowed. The incoming bit
difference is preserved all the way to the destination. -/
theorem across (p : Open x a k) (e : ∀i<a,x i=y i) (j : Nat) (l : j≤k) :
    (run x j (a-↑j) ^^ run y j (a-↑j))=(x a ^^ y a) := by
  induction j with
  | zero => simp [run]
  | succ j ih =>
    have h (i : Int) (q : i<a-↑j) : run x j i=run y j i :=
      light_cone (fun _ _ r => e _ (by omega))
    rw [run,run,Rule30.step,Rule30.step,show a-↑(j+1:Nat)=a-↑j-1 by omega,
        Int.sub_add_cancel,←h _ (by omega),←h (a-↑j-1) (by omega),p _ l,
        ←ih (by omega)]
    exact (show ∀b c d : Bool,(localRule b false c ^^ localRule b false d)=(c ^^ d)
      by decide) _ _ _

/-- The hypothetical high is used to fix the polarity of the
receiver. The actual launch can still send either value. -/
def set (x : Row) (a : Int) (b : Bool) : Row := fun i => if i=a then b else x i

theorem set_here (b : Bool) : set x a b a=b := if_pos rfl

theorem same : set x a (x a)=x := by
  funext i
  unfold set
  split
  · congr 1;omega
  rfl

theorem across_set (p : Open x a k) (b : Bool) (j : Nat) (l : j≤k) :
    (run x j (a-↑j) ^^ run (set x a b) j (a-↑j))=(x a ^^ b) := by
  rw [across p (y:=set x a b) (fun _ e => (if_neg (by omega)).symm) _ l,set_here]

theorem earlier (x : Row) (a : Int) (b : Bool) (i : Int) (j : Nat) (l : i+↑j<a) :
    run (set x a b) j i=run x j i :=
  light_cone (fun _ _ r => if_neg (by omega))

def Loaded (x : Row) (k : Nat) :=
  Open x (11+↑k) k ∧ run (set x (11+↑k) true) k 11=false ∧
    run (set x (11+↑k) true) (k+1) 11=false

theorem Loaded.output (h : Loaded x k) (b : Bool) :
    run (set x (11+↑k) b) k 11=(!b) := by
  have f := across_set h.1 true k (by omega)
  have g := across_set h.1 b k (by omega)
  rw [Int.add_sub_cancel,h.2.1] at f
  rw [Int.add_sub_cancel] at g
  rw [Bool.xor_false,Bool.xor_true] at f
  rw [f] at g
  exact (show ∀a b c : Bool,(!a ^^ c)=(a ^^ b) → c=(!b) by decide) _ _ _ g

theorem Loaded.actual (h : Loaded x k) :
    run x k 11=(!x (11+↑k)) := by
  simpa only [same] using h.output (x (11+↑k))

theorem Loaded.one (h : Loaded x k) (l : 0<k) (b : Bool) :
    run (set x (11+↑k) b) (k-1) 11=false := by
  rw [earlier _ _ _ _ _ (by omega)]
  have q := h.1 (k-1) (by omega)
  rwa [show (11:Int)+↑k-↑(k-1:Nat)-1=11 by omega] at q

theorem Loaded.detect (h : Loaded x k) (l : 0<k) (b : Bool) :
    alarm (set x (11+↑k) b) (k-1) ↔ b=true := by
  rw [alarm,show k-1+1=k by omega,show k-1+2=k+1 by omega,h.one l,h.output]
  cases b <;> simp [h.2.2]

theorem Loaded.heard (h : Loaded x k) (l : 0<k) :
    alarm x (k-1) ↔ x (11+↑k)=true := by
  simpa only [same] using h.detect l (x (11+↑k))

end Wire

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
