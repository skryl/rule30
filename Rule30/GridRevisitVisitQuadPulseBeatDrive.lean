import Rule30.GridRevisitVisitQuadPulseBeatWind

/-!
An endless alternating pair of live markers under one fixed eastern background. The suffix at any finite depth is reused at every power-of-two return and can itself hold a second operation.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle
open Three (East western)
open Ruler (frame)
open Arithmetic (Agree iterate)
open Field.Machine (Fixed.supply Fixed.start)

def Core (x : Row) (b : Bool) := East x 4 ∧ Holds (western x) 0 b
def stock (x : Row) := drop (western x) 36
def panel (b : Bool) (s : Tape) := board (Rec.concat (word b).testBit 36 s)
def assign (x : Row) (z : Bool) : Row := fun p => if p= -29 then z else x p
def pair (b : Bool) := (wave (!b)).reverse ++ (wave b).reverse
def epoch (w k : Nat) := 192*(2^w*k)

variable {x : Row} {b : Bool}

theorem panel_ok (b : Bool) (s : Tape) : Core (panel b s) b ∧ stock (panel b s)=s := by
  obtain ⟨f,g⟩ := installed (Rec.concat (word b).testBit 36 s)
  unfold Core panel stock;rw [g]
  exact ⟨⟨f,by intro j l;rw [Nat.zero_add];exact if_pos l⟩,Rec.tail _ _ _⟩

theorem Core.pin (a : Core x b) : x (-29)=b := raw a.2

theorem Core.change (a : Core x b) (z : Bool) :
    Core (assign x z) z ∧ stock (assign x z)=stock x := by
  have d : ∀b z : Bool, ∀r : Fin 36,
      (if r.val=29 then z else (word b).testBit r.val)=(word z).testBit r.val := by
    decide +kernel
  refine ⟨⟨fun i l => (if_neg (by omega : i≠ -29)).trans (a.1 i l),?_⟩,?_⟩
  · intro r l
    have q := a.2 r l
    simp only [western,Nat.zero_add] at q
    simp only [western,assign,Nat.zero_add,show ((-↑r:Int)= -29)=(r=29) by apply propext;omega,q]
    exact d b z ⟨r,l⟩
  funext j
  exact if_neg (by omega : (-↑(36+j:Nat):Int)≠ -29)

theorem Core.shadows (a : Core x b) (k : Nat) :
    let y := Fixed.supply k false (western x)
    let n := 16+56*k
    Ready y n (3*k) false b ∧ drop y n=western x := by
  obtain ⟨h,f⟩ := Fixed.start k false (western x)
  exact ⟨⟨h,fun r l => (congrFun f r).trans (by simpa only [Nat.zero_add] using a.2 r l)⟩,f⟩

theorem Core.emit (a : Core x b) : Train x 36 0 b := by
  obtain ⟨q,p⟩ := a.shadows 1
  exact report a.1 q.1.pulses p (marker (by decide) q.2) (by decide) (by decide)

theorem Core.next (a : Core x b) :
    Core (frame x 96) (!b) ∧ stock (frame x 96)=fillTrace (wave b).reverse (stock x) := by
  obtain ⟨q,p⟩ := a.shadows 3
  have u := shadow a.1 q.1.pulses p (t:=96) (by decide)
  have f := pulse (i:=1) (by decide) q
  rw [Future,length] at f
  refine ⟨⟨periodic a.1 8,?_⟩,?_⟩
  · rw [←u]
    intro r l
    rw [Nat.zero_add]
    exact (Ready.next (i:=1) q).2 r l
  rw [stock,←u,←Rec.split,Repeat.before,f,Rec.split,p]
  rfl

theorem Core.visit (a : Core x b) (j : Nat) : Core (frame x (96*j)) (alt b j) := by
  induction j with
  | zero => simpa only [Nat.mul_zero,Ruler.origin,alt_zero] using a
  | succ j ih => rw [Nat.mul_succ,Ruler.add,alt_next];exact ih.next.1

theorem Core.cycles (a : Core x b) (k : Nat) :
    Core (frame x (192*k)) b ∧
    stock (frame x (192*k))=iterate (fillTrace (pair b)) k (stock x) := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin];exact ⟨a,rfl⟩
  | succ k ih =>
    obtain ⟨u,f⟩ := ih.1.next
    obtain ⟨g,d⟩ := u.next
    rw [Bool.not_not] at g
    rw [show 192*(k+1)=192*k+96+96 by omega,Ruler.add,Ruler.add,d,f,ih.2,←fill_append]
    exact ⟨g,rfl⟩

theorem Core.returns (a : Core x b) (w k : Nat) :
    Core (frame x (epoch w k)) b ∧ Agree w (stock (frame x (epoch w k))) (stock x) := by
  obtain ⟨v,t⟩ := a.cycles (2^w*k)
  unfold epoch
  rw [t]
  exact ⟨v,(law (pair b)).repeats w k (stock x)⟩

end Quad.Pulse.Beat.Toggle

end Rule30.Grid.Revisit.Visit
