import Rule30.GridRevisitVisitQuadPulseRecallEdit

/-!
A live output is carried into the subsequent register operations while the countdown remains active. A one-cell intervention is represented by an equivalent operand at the preceding turn, so the command table applies to all later turns.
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

namespace Quad.Pulse.Copy
open Arithmetic (Agree)
open Ruler (frame)
open Three (western)
open PairRegister (Data)

def word (b c d e : Bool) := Quad.install 2 (b,c) (d,e) Odometer.blank

def Installed (x : Tape) (n r : Nat) (h b c d e : Bool) :=
  Running x n (2+r) h ∧ input x n (word b c d e)

variable {x y : Tape} {n r j : Nat} {h b c d e z : Bool}

theorem Installed.advance (a : Installed x n r h b c d e) (u : 8192*j≤r) :
    panel (steps x (date j)) n (frame (word b c d e) (98304*j)) ∧
    Running (steps x (98304*j)) n (2+(r-8192*j)) h := by
  have f := a.1
  rw [show 2+r=8192*j+(2+(r-8192*j)) by omega] at f
  have v : 12*(8192*j)=98304*j := by omega
  refine ⟨?_,by rw [←v];exact f.delay⟩
  have r := (Recall.first f.delay).1
  have z : trace (steps x (12*(8192*j))) n (12*(8192*j))=stack (8192*j) := f.pulses.split.1
  rw [show date j=12*(8192*j)+8 by unfold date;omega,steps_add]
  intro m l
  rw [Repeat.before,r,Repeat.before x,z]
  have w := fillLocalMany (fillLocalMany a.2 (stack (8192*j))) (Dispatch.idle 8) m l
  have g : State (word b c d e) 2 (b,c) (d,e) := ready _ _ _ _
  rw [spun g.pair.clock.east,v] at w
  exact w

theorem Installed.panel (a : Installed x n r h b c d e) :
    Pulse.panel (steps x 8) n (word b c d e) := by
  have v := (a.advance (j:=0) (by omega)).1
  rw [Nat.mul_zero,Ruler.origin] at v
  exact v

theorem Installed.active (a : Installed x n r h b c d e) (l : 0<r) :
    Contact (steps x 53) n true b c d e := by
  have f := (Recall.first a.1).2
  rw [Recall.entry,if_neg (by omega)] at f
  rw [show 53=8+45 from rfl,steps_add]
  exact Probe.waiting a.panel (ready _ _ _ _) f

def old (b z : Bool) := z ^^ b
def upper (b c e z : Bool) := e ^^ ((!b) && (c ^^ z))

def model (x : Tape) (n : Nat) (b c d e z : Bool) :=
  Rec.concat x n (mount (word b (old b z) d (upper b c e z)))

theorem Installed.modelled (a : Installed x n r h b c d e) (hn : 2≤n) (z : Bool) :
    Installed (model x n b c d e z) n r h b (old b z) d (upper b c e z) := by
  refine ⟨ShortGate.ahead hn a.1 (fun j l => (if_pos l).symm),?_⟩
  intro j _
  rw [model,Rec.tail]

theorem Installed.compare (a : Installed x n r h b c d e) (hn : 2≤n) (l : 0<r) (z : Bool) :
    Agree (n+42) (set x n 54 39 z) (steps (model x n b c d e z) 54) := by
  have u := a.modelled hn z
  let y := model x n b c d e z
  have p : Agree n x y := fun _ l => (if_pos l).symm
  have g : Agree 39 (western (word b c d e)) (western (word b (old b z) d (upper b c e z))) := by
    intro j tj
    have t : ∀b c d e z : Bool,∀j : Fin 39,(repr b c d e).testBit j.val=
        (repr b (old b z) d (upper b c e z)).testBit j.val := by decide +kernel
    exact (raw (ready 2 (b,c) (d,e) Odometer.blank) j (by omega)).trans
      ((t b c d e z ⟨j,tj⟩).trans ((raw (ready 2 (b,old b z) (d,upper b c e z)
        Odometer.blank) j (by omega)).symm))
  have m : Agree (n+39) (steps x 8) (steps y 8) := by
    intro j t
    by_cases r : j<n
    · exact same p 8 j r
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt r)
    exact (a.panel k (by omega)).trans ((g _ (by omega)).trans ((u.panel k (by omega)).symm))
  have w := same m 46
  rw [←steps_add,←steps_add] at w
  have f := a.active l
  have v := u.active l
  intro j t
  by_cases g : j<n+39
  · rw [set,RingScan.replace,if_neg (Nat.ne_of_lt g)];exact w _ g
  rcases (by omega : j=n+39 ∨ j=n+40 ∨ j=n+41) with rfl|rfl|rfl
  · rw [set,RingScan.replace,if_pos rfl,steps,v.toffoli]
    cases b <;> cases z <;> rfl
  · rw [set,RingScan.replace,if_neg (by omega),steps,f.guard,steps,v.guard]
  rw [set,RingScan.replace,if_neg (by omega),steps,f.gate,steps,v.gate]
  cases b <;> cases c <;> cases d <;> cases e <;> cases z <;> rfl

def visible (x : Tape) (n t : Nat) :=
  ((steps x t (n+38),steps x t (n+39)),steps x t (n+40),steps x t (n+41))

theorem Installed.visible (a : Installed x n r h b c d e) (u : 8192*j≤r) :
    Copy.visible x n (date j)=registers 2 ((b,c),d,e) j := by
  have f := (a.advance u).1
  have y : State (word b c d e) 2 (b,c) (d,e) := ready _ _ _ _
  have g := (y.read j).2.2
  rw [←g]
  exact Prod.ext (Prod.ext (f 38 (by decide)) (f 39 (by decide)))
    (Prod.ext (f 40 (by decide)) (f 41 (by decide)))

theorem Installed.edited (a : Installed x n r h b c d e) (hn : 2≤n) (z : Bool)
    (p : 0<j) (u : 8192*j≤r) :
    let y := set x n 54 39 z
    Copy.visible y n (date j-54)=registers 2 ((b,old b z),d,upper b c e z) j ∧
    Running (steps y (98304*j-54)) n (2+(r-8192*j)) h := by
  have w := a.compare hn (by omega) z
  have v := a.modelled hn z
  have g := same w (date j-54)
  have q := same w (98304*j-54)
  rw [←steps_add,Nat.add_sub_of_le (by unfold date;omega : 54≤date j)] at g
  rw [←steps_add,Nat.add_sub_of_le (by omega : 54≤98304*j)] at q
  refine ⟨?_,ShortGate.ahead hn (v.advance u).2 (fun t l => (q _ (by omega)).symm)⟩
  rw [←v.visible u]
  exact Prod.ext (Prod.ext (g (n+38) (by omega)) (g (n+39) (by omega)))
    (Prod.ext (g (n+40) (by omega)) (g (n+41) (by omega)))

end Quad.Pulse.Copy

end Rule30.Grid.Revisit.Visit
