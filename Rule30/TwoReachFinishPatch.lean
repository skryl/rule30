import Rule30.TwoReachFinishTimed
import Rule30.Locality

/-!
Finite, zero-padded input for both ordinary execution and the single
cell intervention. The omitted part cannot reach either use of a
live input pin before that pin has been consumed.
-/
namespace Rule30.Two.Reach.High.Finish
open Rule30.Two.Feedback.Five
open Rule30.Two.Feedback.Five (Device)
open Routing.Op (Pins)
open Ray (Label Table)
open Recurrent (frame toggle)
open Adaptive (Card)

variable {m t n k : Nat} {ds : List Card} {x z : Row} {q : Bool}

def extent (k : Nat) (ds : List Card) := width k ds+Adaptive.cells ds

theorem limited (e : Emits x (lane k ds) q)
    (same : ∀ i, -(extent k ds:Int)≤i → z i=x i) : Timed k ds q z := by
  have live := (same 0 (by omega)).trans e.2.1
  have guard := (same 1 (by omega)).trans e.2.2
  have v := (Adaptive.branch false k).send (w:=Adaptive.cells ds)
    (x:=z) (y:=Adaptive.tape ds) (fun i lo hi => (same _ lo).trans (e.1 i hi)) guard
  rw [live,show (Adaptive.branch false k).act q=q by cases q <;> rfl] at v
  obtain ⟨a,b,c,d⟩ := v
  have f := Adaptive.runTape ds b d
  rw [c] at f
  exact ⟨live,a,b,c,d,f.1,f.2.1⟩

def boundL (d : Device) (k : Nat) (ds : List Card) : Nat :=
  19*d.cost+extent k ds

def crop (l : Nat) (x : Row) : Row := fun j => if -(l:Int)≤j then x j else false

theorem truncated {d : Device} (e : Emits (send x d) (lane k ds) q)
    (same : ∀ j, -(boundL d k ds:Int)≤j → z j=x j) :
    Timed k ds q (send z d) := by
  apply limited e
  intro i hi
  rw [position,position]
  apply light_cone
  intro j lo _
  apply same
  unfold boundL
  omega

theorem transferred {d f : Device} (e : Emits (send (toggle (frame x d.cost) 7) f) (lane k ds) q) :
    let z := crop (boundL (d.seq f) k ds) x
    Timed k ds q (send (toggle (frame z d.cost) 7) f) := by
  apply truncated e
  intro j lo
  have h : frame (crop (boundL (d.seq f) k ds) x) d.cost j=frame x d.cost j := by
    unfold frame
    apply light_cone
    intro i hi _
    rw [crop,if_pos]
    unfold boundL at *
    rw [Device.cost_seq]
    omega
  simp only [toggle,h]

def board (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat)
    (g : Label m → Bool) (k : Nat) (ds : List Card) : Row :=
  crop (boundL (device t p s n g) k ds) (input t p s n g (lane k ds))

def radius (t : Nat) (q : Label m) (n k : Nat) (ds : List Card) :=
  19*(price t q (earlier n+1)+10)+extent k ds

theorem blank (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat)
    (g : Label m → Bool) (k : Nat) (ds : List Card) (j : Int)
    (h : j< -(radius t s.pc n k ds:Int) ∨ 8≤j) :
    board t p s n g k ds j=false := by
  rw [board,crop,boundL,length]
  unfold radius at h
  split
  · rw [input,slot,if_neg (by omega),if_neg (by omega)]
  rfl

theorem execute (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat)
    (g : Label m → Bool) (k : Nat) (ds : List Card) :
    Timed k ds (yes p s n g) (send (board t p s n g k ds) (device t p s n g)) :=
  truncated (launch _ _ _ _ _ _) (fun _ h => if_pos h)

theorem revise (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat)
    (g : Label m → Bool) (k : Nat) (ds : List Card)
    (h : (origin t p s n).val.testBit 1=true) :
    let z := frame (board t p s n g k ds) (front t p s n).cost
    Timed k ds (output t p s n g (Register.swap (origin t p s n)))
      (send (toggle z 7) (terminal t p s n g)) :=
  transferred (d:=front t p s n) (counterfactual _ _ _ _ _ _ h)

end Rule30.Two.Reach.High.Finish
