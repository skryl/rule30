import Rule30.LampStopCrystalInstall

/-!
The common snapshot test rings on either finite ending and
stays silent on infinite input. For seven-group alignments
one specific broken comparison also reads the extra-pulse bit.
That scheduled read is separate from all-time detection.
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

def site (n : Nat) : Int := -↑n-785
def witness (i : Nat) (b : Bool) := whenAt i b ((561+48*i-b.toNat+27)/28)

theorem window (h : Armed y n i b) :
    ∃s,witness i b≤s ∧ s≤witness i b+27 ∧ Fires (Rule30.run y s) (site n) := by
  let k := (561+48*i-b.toNat+27)/28
  have e : whereAt n i b k≤site n ∧ (site n-whereAt n i b k).toNat≤27 := by
    have z : b.toNat≤1 := by cases b <;> decide
    unfold k whereAt site
    omega
  obtain ⟨s,q,r,g⟩ := reaches e.1 (broken h k)
  exact ⟨s,q,Nat.le_trans r (Nat.add_le_add_left e.2 _),g⟩

theorem fixed (i : Nat) (b : Bool) :
    (∀t,t<48*i → ¬Fires (Rule30.run (board (some (4*i+b.toNat))) t) (-821)) ∧
    (∃t,witness i b≤t ∧ t≤witness i b+27 ∧
        Fires (Rule30.run (board (some (4*i+b.toNat))) t) (-821)) ∧
    (∀t,∃s,t≤s ∧ Fires (Rule30.run (board (some (4*i+b.toNat))) s) (-821)) :=
  by
    have z := window (installed i b)
    rw [show site 36=(-821 : Int) by decide] at z
    exact ⟨fun _ a=>before (installed i b) (-821) (by decide) a,z, often (installed i b) (-821)⟩

theorem silent (t : Nat) : ¬Fires (Rule30.run (board none) t) (-821) :=
  quiet supplied (-821) (by decide) t

private theorem bits (h : Shows y n (front b)) :
    frame y 47 (1-↑n)=true ∧ frame y 95 (1-↑n)= !b := by
  have v (p q : Bool) : (Growth.triple p q).bit=q := by cases p <;> cases q <;> decide
  have g (t : Nat) (l : t<(front b).length) :
      frame y t (1-↑n)=(front b)[t].bit := by
    rw [←h t l,Quad.Pulse.Beat.Toggle.trit,v]
  rw [g _ (by cases b <;> decide),g _ (by cases b <;> decide)]
  cases b <;> exact ⟨rfl,rfl⟩

theorem answer (h : Armed y n (7*m) b) :
    Rule30.run y (1571+984*m) (site n)=true ∧
    Rule30.run y (1619+984*m) (site n+48)= !b := by
  have g := (orbit (i:=7*m) (b:=b) h.1 h.2.1 h.2.2 (20+12*m)).1
  rw [film] at g
  have q := bits (skip g)
  rw [List.length_reverse,train_len,show pulse48.reverse.length=48 by rfl,
    List.length_nil,Nat.add_zero] at q
  simp only [←Ruler.add,←Nat.add_assoc] at q
  rw [show 444+54*(20+12*m)+48*(7*m)+47=1571+984*m by omega,
    show 444+54*(20+12*m)+48*(7*m)+95=1619+984*m by omega,
    Ruler.frame,Ruler.frame,
    show 1-↑(n+717+82*(20+12*m):Nat)+↑(1571+984*m:Nat)=site n by unfold site;omega,
    show 1-↑(n+717+82*(20+12*m):Nat)+↑(1619+984*m:Nat)=site n+48 by unfold site;omega] at q
  exact q

theorem aligned (h : Armed y n (7*m) b) :
    Fires (Rule30.run y (1571+984*m+(!b).toNat)) (site n) := by
  have f := broken h (20+12*m)
  rw [show whenAt (7*m) b (20+12*m)=1571+984*m+(!b).toNat by
    unfold whenAt;cases b <;> simp <;> omega] at f
  cases b
  · right
    rwa [show whereAt n (7*m) false (20+12*m)=site n+1 by unfold whereAt site;simp;omega] at f
  · left
    rwa [show whereAt n (7*m) true (20+12*m)=site n by unfold whereAt site;simp;omega] at f

end Field.Crystal.Watch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
