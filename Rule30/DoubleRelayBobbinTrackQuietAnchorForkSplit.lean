import Rule30.DoubleRelayBobbinTrackQuietAnchorForkEdit

/-! One raw opening sends two rays in opposite directions.
A flip at launch reaches both. Once separate, either can be
edited independently on the very same time slice. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Fork
open Watched (alarm)
open Watched.Control
open Watched.Control.Motion
open Watched.Control.Motion.Vault
open Watched.Control.Motion.Vault.Ray (walk wire Report unit finish)
open Watched.Control.Twelve.Guard (countFor)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

theorem carry {x y : Row} {i : Int} {a : Bool}
    (e : x i=(y i ^^ a)) (h : ∀s>i,x s=y s) (t : Nat) :
    run x t (i+↑t)=(run y t (i+↑t) ^^ a) ∧ ∀s>i+↑t,run x t s=run y t s := by
  cases a
  · rw [Bool.xor_false] at e ⊢
    have p : ∀s≥i,x s=y s := by
      intro s l
      rcases show i=s ∨ i<s by omega with rfl|u
      · exact e
      exact h _ u
    refine ⟨Ruler.same p t i (Int.le_refl _),fun s l => ?_⟩
    have r := Ruler.same p t (s-↑t) (by omega)
    rwa [Ruler.frame,Ruler.frame,Int.sub_add_cancel] at r
  rw [Bool.xor_true] at e ⊢
  have p : Rightmost x y i := ⟨by rw [e];cases y i <;> decide,h⟩
  exact ⟨Bool.eq_not_of_ne (p.after t).1,(p.after t).2⟩

def trial (n d x j : Nat) (a b : Bool) := pair n d x j (2*j) a b

theorem trial_shape (n d x j : Nat) (a b : Bool) :
    trial n d x j a b=hit (hit (run (row n d x) (n+j)) (left n d j) a) (right n d j) b := by
  rw [trial,pair,show left n d j+↑(2*j:Nat)=right n d j by unfold left right;omega]

theorem origin_test (n d x : Nat) (a : Bool) :
    let z := hit (run (row n d x) n) (source n d+↑n) a
    Report z (due n d-n) ((walk x n).testBit 0 ^^ a) ∧
    ∀t,run z t (source n d+↑n+↑t)=((walk x (n+t)).testBit 0 ^^ a) := by
  dsimp only
  have s := switched n x 0 a false (Nat.zero_le d)
  simp only [pair,left,Nat.add_zero,Int.natCast_zero,Int.sub_zero,Int.add_zero,
    swap,if_true,Bool.xor_false] at s
  refine ⟨s,fun t => ?_⟩
  have e := (carry (at_site (run (row n d x) n) (source n d+↑n) a)
    (fun j g => by rw [hit,if_neg (Int.ne_of_gt g)]) t).1
  rw [e,←run_add,←show right n d t=source n d+↑n+↑t from rfl,east_bit]

theorem independent {n d x j : Nat} (a b : Bool) (pos : 0<j) (l : j≤d) :
    let z := trial n d x j a b
    Report z (due n d-(n+j)) ((walk x n).testBit 0 ^^ a) ∧
    ∀t,run z t (right n d (j+t))=((walk x (n+j+t)).testBit 0 ^^ b) ∧
      ∀s>right n d (j+t),run z t s=run (row n d x) (n+j+t) s := by
  have s := switched n x (2*j) a b l
  rw [if_neg (by omega : 2*j≠0),Bool.xor_false] at s
  dsimp only
  refine ⟨s,fun t => ?_⟩
  have r : left n d j<right n d j := by unfold left right;omega
  have e : trial n d x j a b (right n d j)=(run (row n d x) (n+j) (right n d j) ^^ b) := by
    rw [trial_shape,at_site,hit,if_neg (Int.ne_of_gt r)]
  have c := carry e (fun i h => by
    rw [trial_shape,hit,if_neg (Int.ne_of_gt h),hit,if_neg (by omega)]) t
  rw [←run_add,show right n d j+↑t=right n d (j+t) by unfold right;omega] at c
  have f := east_bit n d x (j+t)
  rw [←Nat.add_assoc] at f
  exact ⟨c.1.trans (congrArg (· ^^ b) f),c.2⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Fork
