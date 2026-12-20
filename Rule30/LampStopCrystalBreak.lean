import Rule30.LampStopCrystalDetector

/-!
The two possible terminators differ from the idle carrier after
47 or 48 extra ticks. Each recurrent copy exposes a broken pair
28 physical sites west of the preceding one.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Crystal.Watch
open Fifteen Branch Pick Short Twin Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Rule30.Grid.Revisit.Visit
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (Shows trit)
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet
open Three (western)
variable {x y : Row} {n i k j t m : Nat} {b : Bool} {r a : Int}

def Armed (x : Row) (n i : Nat) (b : Bool) :=
  2≤n ∧ Shows x n ((stack (4*i+b.toNat)).reverse++face) ∧
  drop (Three.western x) n=load stock

def Dormant (x : Row) (n : Nat) :=
  2≤n ∧ (∀j, Shows x n (stack j).reverse) ∧ drop (Three.western x) n=load stock

def whenAt (i : Nat) (b : Bool) (k : Nat) := 444+54*k+48*i+(48-b.toNat)
def whereAt (n i : Nat) (b : Bool) (k : Nat) : Int :=
  -↑n-224-28*↑k+48*↑i-↑b.toNat

private theorem edge (h : Shows y n (front b)) :
    frame y (48-b.toNat+48) (1-↑n)≠frame y (48-b.toNat) (1-↑n) := by
  have v (p q : Bool) : (Growth.triple p q).bit=q := by cases p <;> cases q <;> decide
  have g (t : Nat) (l : t<(front b).length) :
      frame y t (1-↑n)=(front b)[t].bit := by
    rw [←h t l,Quad.Pulse.Beat.Toggle.trit,v]
  rw [g _ (by cases b <;> decide),g _ (by cases b <;> decide)]
  cases b <;> exact (by decide : false≠true)

theorem broken (a : Armed y n i b) (k : Nat) :
    frame (Rule30.run y (whenAt i b k)) 48 (whereAt n i b k)≠
      Rule30.run y (whenAt i b k) (whereAt n i b k) := by
  have h := (orbit (i:=i) (b:=b) a.1 a.2.1 a.2.2 k).1
  rw [film] at h
  have q := edge (skip h)
  rw [List.length_reverse,train_len,show pulse48.reverse.length=48 by rfl,
    List.length_nil,Nat.add_zero] at q
  simp only [←Ruler.add,←Nat.add_assoc] at q
  rw [Ruler.frame,Ruler.frame,show 1-↑(n+717+82*k:Nat)+↑(444+54*k+48*i+(48-b.toNat):Nat)
        =whereAt n i b k by unfold whereAt;cases b <;> simp <;> omega,
    show 1-↑(n+717+82*k:Nat)+↑(444+54*k+48*i+(48-b.toNat)+48:Nat)
        =whereAt n i b k+↑(48:Nat) by unfold whereAt;cases b <;> simp <;> omega] at q
  rw [Ruler.frame,←Rule30.run_add]
  exact q

theorem often (h : Armed y n i b) (a : Int) (t : Nat) :
    ∃s, t≤s ∧ Fires (Rule30.run y s) a := by
  let k := t + ((whereAt n i b 0-a).toNat+27)/28
  obtain ⟨s,l,_,w⟩ := reaches (j:=a)
    (by unfold k whereAt;omega) (broken h k)
  exact ⟨s, by unfold whenAt k at l;omega,w⟩

end Field.Crystal.Watch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
