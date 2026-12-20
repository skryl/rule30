import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalOrbit

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A pure Q input converts into the period-48 carrier forever.
This is stated directly for two-sided rows. No finite bound on
the duration of the clock is assumed.
-/

namespace Field.Crystal
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}
open Rule30.Grid.Revisit.Visit
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (Shows)
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet

variable {y : Row} {b : Bool}

theorem regular : Steady (stack 4) layer.reverse entry 717 := by
  apply steady <;> decide +kernel

theorem preTape (hn : 2≤n) (h : Future x n (stack (4*j)).reverse)
    (d : drop x n=load stock) :
    Future x (n+717) (Twin.train layer.reverse [] j).reverse := by
  have q : Piece [] [] 717 entry := by intro _ _ _ _ _;rfl
  rw [groups] at h
  have u : Future x n (film (stack 4) j []) := by rwa [film,List.append_nil]
  have e := q.lift regular rfl j hn u (Stage.unpack d).1
  rwa [film,List.append_nil] at e

theorem pre (hn : 2≤n) (h : ∀j, Shows y n (stack j).reverse)
    (d : drop (Three.western y) n=load stock) (j : Nat) :
    Shows y (n+717) (Twin.train layer.reverse [] j).reverse := by
  let m := 96*j
  have v := Lane.view y m
  have f := (v.history hn (u:=(stack (4*j)).reverse) (by
    rw [List.length_reverse,stack,train_size];unfold m;omega)).mpr (h _)
  have u := preTape (j:=j) (by omega) f ((v.tail (w:=n) (by omega)).trans d)
  rw [Nat.add_assoc] at u
  exact (v.history (by omega) (by
    rw [List.length_reverse,train_len,show layer.reverse.length=48 by rfl,
      List.length_nil];unfold m;omega)).mp u

private theorem arrange (j : Nat) :
    (Twin.train layer.reverse [] (j+10)).reverse=
    lead++((Twin.train pulse48.reverse [] j).reverse++pulse48.take 36) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show j+1+10=j+10+1 by omega,Twin.train,List.reverse_append,
      List.reverse_reverse,ih,List.append_assoc,List.append_assoc]
    rw [Twin.train,List.reverse_append,List.reverse_reverse,List.append_assoc]
    rfl

theorem quietTape (h : Future x (n+717) (Twin.train layer.reverse [] (j+10)).reverse)
    (d : drop x n=load stock) :
    Future (steps x 444) (n+717) (Twin.train pulse48.reverse [] j).reverse ∧
    drop (steps x 444) (n+717)=stock := by
  rw [arrange,←List.reverse_reverse lead] at h
  obtain ⟨p,q⟩ := Live.split h
  obtain ⟨u,_⟩ := Live.split q
  rw [At] at u p
  have a : drop x (n+717)=Repeat.unscan lead.reverse stock := (Stage.unpack d).2
  refine ⟨?_,?_⟩
  · rw [Future,List.length_reverse,List.reverse_reverse]
    exact u
  · rw [Repeat.before,show trace (steps x 444) (n+717) 444=lead.reverse from p,a,Repeat.packed]

theorem eternal (hn : 2≤n) (h : ∀j, Shows y n (stack j).reverse)
    (d : drop (Three.western y) n=load stock) :
    (∀j, Shows (frame y 444) (n+717) (Twin.train pulse48.reverse [] j).reverse) ∧
    drop (Three.western (frame y 444)) (n+717)=stock := by
  suffices z : ∀j, Shows (frame y 444) (n+717) (Twin.train pulse48.reverse [] j).reverse ∧
      drop (Three.western (frame y 444)) (n+717)=stock from ⟨fun j => (z j).1,(z 0).2⟩
  intro j
  let m := 96*(j+10)
  have v := Lane.view y m
  have f := (v.history hn (u:=(stack (4*(j+10))).reverse) (by
    rw [List.length_reverse,stack,train_size];unfold m;omega)).mpr (h _)
  have z := (v.tail (w:=n) (by omega)).trans d
  obtain ⟨p,r⟩ := quietTape (j:=j) (preTape (by omega) f z) z
  rw [Nat.add_assoc] at p r
  refine ⟨((v.advance _).history (by omega) ?_).mp p,?_⟩
  · rw [List.length_reverse,train_len,show pulse48.reverse.length=48 by rfl,List.length_nil]
    unfold m;omega
  exact ((v.advance _).tail (by unfold m;omega)).symm.trans r

end Field.Crystal

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
