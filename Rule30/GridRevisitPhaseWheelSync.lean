import Rule30.GridRevisitPhaseWheelHold
import Rule30.RoutingSync

/-!
Every 199-cell sixth of every phase of an idle 1194-cell plate
contains a synchronizing 010. Inverting a finite computation in
this background can cost no more than one such block per tick.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Wheel.Hold
open HiddenFollow.Phase (Border pair eff body span)
open HiddenFollow.Phase.Tap (Supply)
open Routing.Sync (Mark slide undo)
open Ruler (frame)

def offsets : Nat :=
  0xf0c0101021c010318080d000202000001010606090700000e0a0e000401130005011b00010a0c0508010600120a01000b0a09040d010500010a01090b1616020b080c0c01070003030502112d080c1806040f1700020f0305070c0606070402000101010507080c0b0701000405010e0a060b130906010b0f0905050901050f1e0a000e011505010513050a060a04050000020b0c00050a06020404040301010b030504000500080f03050a0f020a0406030720090305020f020120061b061b0802020102010107060d16

def spot (p b : Nat) := (offsets >>> (8*(6*p+b)))%256

def valid (p b : Nat) :=
  let w := body true p
  let k := spot p b
  let r := 199*b+k
  k+3≤199 ∧ w.testBit r=false ∧ w.testBit (r+1)=true ∧ w.testBit (r+2)=false

set_option maxRecDepth 5000
set_option exponentiation.threshold 1400
set_option maxHeartbeats 15000000 in
theorem marks : ∀p : Fin 34, ∀b : Fin 6, valid p.val b.val := by
  unfold valid
  decide +kernel

theorem advance (p : Nat) (r : Int) (l : r<0) :
    slide (idle 0 p) 1 r=idle 0 (p+1) r := by
  have a : Border (idle 0 p) 0 p := by
    refine ⟨pair p,?_,?_⟩
    · intro k _
      rw [idle,if_neg (by omega),show ((0:Int)+↑k-0).toNat=k by omega]
    have m := (by decide : ∀u : Fin 34,eff (pair u.val)=pair u.val) ⟨p%34,by omega⟩
    simpa only [pair,Nat.mod_mod] using m
  have h : Supply (frame (idle 0 p) 1) 0 (p+1) :=
    (ready 0 p).wait (by
      intro i hi
      rw [show i=0 by omega,Ruler.origin]
      exact a) rfl
  exact agrees h r l

theorem marker (p k : Nat) :
    ∃m : Int,-199*↑(k+1:Nat)≤m ∧ m+3≤ -199*↑k ∧ Mark (idle 0 p) m := by
  let b := 5-k%6
  let q := p+13*(k/6)
  let a := spot (q%34) b
  have v : valid (q%34) b := marks ⟨q%34,by omega⟩ ⟨b,by unfold b;omega⟩
  obtain ⟨l,f,g,h⟩ := v
  change a+3≤199 at l
  have d : span true=1194 := rfl
  have m := (skip (ready 0 p) (k/6)).head
  have u (t : Nat) (ht : t≤2) :
      idle 0 p (-199*↑(k+1:Nat)+↑a+↑t)=(body true (q%34)).testBit (199*b+a+t) := by
    rw [body,Nat.mod_mod]
    have e := m (199*b+a+t) (by unfold b;omega)
    rw [HiddenFollow.Phase.body,
      show (0:Int)-1194*↑(k/6:Nat)-↑(span true)+↑(199*b+a+t:Nat)=
        -199*↑(k+1:Nat)+↑a+↑t by unfold b;omega] at e
    exact e
  refine ⟨-199*↑(k+1:Nat)+↑a,by omega,by omega,?_⟩
  have e := u 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at e
  exact ⟨e.trans f,(u 1 (by decide)).trans g,(u 2 (by decide)).trans h⟩

variable {x : Row} {p k t : Nat}

theorem undoOne (h : ∀r : Int,r< -199*↑k → frame x 1 r=idle 0 (p+1) r) :
    ∀r : Int,r< -199*↑(k+1:Nat) → x r=idle 0 p r := by
  obtain ⟨m,l,v,g⟩ := marker (p+1) k
  have u : Mark (slide (idle 0 p) 1) m := by
    rw [Mark,advance p _ (by omega),advance p _ (by omega),advance p _ (by omega)]
    exact g
  intro r b
  have a (i : Int) (e : i<m+3) : slide x 1 i=slide (idle 0 p) 1 i := by
    rw [advance p _ (by omega)]
    exact h _ (by omega)
  have z : Routing.Sync.Strip (slide (idle 0 p) 1) (slide x 1) (slide (idle 0 p) 1) r (m+3) :=
    ⟨a,fun i _ e => a i e⟩
  exact (undo z u (by omega)).same _ (by omega)

theorem undoAll (h : ∀r : Int,r< -199*↑k → frame x t r=idle 0 (p+t) r) :
    ∀r : Int,r< -199*↑(k+t:Nat) → x r=idle 0 p r := by
  induction t generalizing k with
  | zero => simpa [Ruler.origin] using h
  | succ t ih =>
    rw [Ruler.add,Nat.add_succ] at h
    rw [show k+(t+1)=k+1+t by omega]
    exact ih (undoOne h)

end Rule30.Grid.Revisit.PhaseCounter.Wheel.Hold
