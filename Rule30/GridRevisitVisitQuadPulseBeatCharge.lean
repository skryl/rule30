import Rule30.GridRevisitVisitQuadPulseBeatDrive

/-!
A finite returned portion of western stock re-arms a conditional launch. The 36-cell controller itself emits on every visit. Each gain stage accepts that emission and produces one more pulse on the low branch. The waiting counter and its marker are represented here directly by physical two-cell histories.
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
open Arithmetic (Agree)
open Twin.Stage
open Charge (bank gains)
open Field.Machine (Fixed.supply Fixed.start)

def port (m : Nat) := 36+152*m
def amount (m : Nat) (b : Bool) := if b then 0 else m
def gross (m : Nat) (b : Bool) := (8+(!b).toNat)*m
def Armed (x : Row) (m r : Nat) (b : Bool) (s : Tape) :=
  Core x b ∧ Agree (152*m+r) (stock x) (bank m s)
def Sends (x : Row) (m r : Nat) (b : Bool) (s : Tape) :=
  Train x (port m) (gross m b) b ∧
  Train (frame x (96*m)) (port m) (amount m b) b ∧
  Agree r (drop (western (frame x (96*m))) (port m)) s

variable {x : Row} {y s : Tape} {n m r : Nat} {b : Bool}

theorem gain (hn : 2≤n) (h : Running y n 0 b)
    (e : Agree (152*m+r) (drop y n) (bank m s)) :
    Running y (n+152*m) (gross m b) b ∧
    Running (steps y (96*m)) (n+152*m) (amount m b) b ∧
    Agree r (drop (steps y (96*m)) (n+152*m)) s := by
  let z := Rec.concat y n (bank m s)
  have eq : Agree (n+152*m+r) y z := by
    intro j l
    by_cases t : j<n
    · exact (if_pos t).symm
    have u := e (j-n) (by omega)
    rw [drop,Nat.add_sub_of_le (by omega)] at u
    exact u.trans (if_neg t).symm
  have hz := ShortGate.ahead (y:=z) hn h (fun j l => eq _ (by omega))
  have d : drop z n=bank m s := Rec.tail _ _ _
  have a := (Charge.fuel (j:=m) (s:=reserve (8*m) s) hn hz d).1
  rw [Nat.zero_add] at a
  obtain ⟨f,u⟩ := Charge.balance hn hz d
  have e' := Pulse.same eq (96*m)
  refine ⟨ShortGate.ahead (by omega) a (fun j l => (eq j (by omega)).symm),
    ShortGate.ahead (by omega) f (fun j l => (e' j (by omega)).symm),?_⟩
  rw [←u]
  exact fun j l => e' _ (by omega)

theorem Armed.send (a : Armed x m r b s) : Sends x m r b s := by
  let k := 4*m+1
  let n := 16+56*k
  let y := Fixed.supply k false (western x)
  obtain ⟨q,u⟩ := a.1.shadows k
  have d : drop y (n+36)=stock x := by rw [Rec.split];exact congrArg (fun v => drop v 36) u
  have z : Agree (152*m+r) (drop y (n+36)) (bank m s) := by rw [d];exact a.2
  obtain ⟨w,f,p⟩ := gain (by omega) (marker (by omega) q.2) z
  rw [Nat.add_assoc n 36] at w f p
  have v := shadow a.1.1 q.1.pulses u (t:=96*m) (by unfold k;omega)
  have e := q.1
  rw [show 3*k=8*m+(4*m+3) by unfold k;omega] at e
  have h := e.delay
  rw [show 12*(8*m)=96*m by omega] at h
  refine ⟨report a.1.1 q.1.pulses u w (by unfold port;omega) ?_,?_,?_⟩
  · cases b <;> unfold gross k <;> simp <;> omega
  · have g : East (frame x (96*m)) 4 := by rw [show 96*m=12*(8*m) by omega];exact periodic a.1.1 _
    exact report g h.pulses v f (by unfold port;omega) (by unfold amount;split <;> omega)
  rw [Rec.split,v] at p
  exact p

theorem Armed.repeat (a : Armed x m r b s) (k : Nat) :
    Armed (frame x (epoch (152*m+r) k)) m r b s := by
  obtain ⟨u,e⟩ := a.1.returns (152*m+r) k
  exact ⟨u,fun j l => (e j l).trans (a.2 j l)⟩

theorem Armed.change (a : Armed x m r b s) (z : Bool) : Armed (assign x z) m r z s := by
  obtain ⟨u,e⟩ := a.1.change z
  exact ⟨u,by rw [e];exact a.2⟩

end Quad.Pulse.Beat.Toggle

end Rule30.Grid.Revisit.Visit
