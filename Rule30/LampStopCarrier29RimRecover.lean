import Rule30.LampStopCarrier29RimSite

/-! Transfer the same first-event theorem across a single diagnostic edit. The auxiliary
preimage below is only a proof witness for the post-edit suffix. The experiment keeps its
actual history through the edit date. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

namespace Output
open Rearm (West preload Machine)

variable {x y : Row} {s E n T k : Nat} {b : Bool}

theorem preimage (l : 2≤s) (a : ∀i≥(1:Int)-↑s,y i=frame x E i) :
    ∃z,frame z E=y := by
  let u : Trace := (List.range E).map (trit x s)
  let z : Row := fun j => if j≤ -↑s then preload u (West y s) (-j-↑s).toNat else x j
  have f : ∀i≥(1:Int)-↑s,z i=x i := fun i q => if_neg (by omega)
  have g : Shows z s u := by
    intro i q
    unfold u at q ⊢
    rw [List.getElem_map,List.getElem_range,
      Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,
      Ruler.same f _ _ (by omega),Ruler.same f _ _ (by omega)]
  have h : West z s=preload u (West y s) := by
    funext i
    rw [West,drop,Three.western]
    dsimp only [z]
    rw [if_pos (by omega),show ((- -↑(s+i:Nat):Int)-↑s).toNat=i by omega]
  have q := Rearm.release l g h
  rw [show u.length=E by simp [u]] at q
  refine ⟨z,?_⟩
  funext i
  by_cases p : 1-↑s≤i
  · exact (Ruler.same f _ _ p).trans (a i p).symm
  have c := congrFun q (-i-↑s).toNat
  rw [West,West,drop,drop,Three.western,Three.western,
    show (-↑(s+(-i-↑s).toNat:Nat):Int)=i by omega] at c
  exact c

def aperture (n T : Nat) := n+5410+293*distance T
def site (n T E s : Nat) : Int := ↑(aperture n T)+1+↑E-↑s
def altered (v : Row) (i : Int) (b : Bool) : Row := fun j => if j=i then b else v j

theorem reading (x : Row) (n T E s : Nat) :
    run (receiver x n T) E (site n T E s)=frame x E (-↑s) := by
  rw [receiver,site,aperture,translation,Ruler.frame]
  congr 1
  omega

theorem compare (f : frame y E=Quad.Pulse.Beat.Toggle.Meet.force (frame x E) s b) :
    run (receiver y n T) E=altered (run (receiver x n T) E) (site n T E s) b := by
  funext j
  rw [receiver,receiver,translation,altered,translation,site,aperture]
  have e := congrFun f (j-↑(n+5410+293*distance T:Nat)-1-↑E)
  rw [Ruler.frame,Quad.Pulse.Beat.Toggle.Meet.force,Ruler.frame,
    show (j-↑(n+5410+293*distance T:Nat)-1-↑E+↑E:Int)=j-↑(n+5410+293*distance T:Nat)-1 by omega] at e
  by_cases h : j=↑(n+5410+293*distance T:Nat)+1+↑E-↑s
  · rw [if_pos h];rw [if_pos (by omega)] at e;exact e
  rw [if_neg h];rw [if_neg (by omega)] at e;exact e

theorem later (h : First x T b) (l : E≤T) : First (run x E) (T-E) b := by
  obtain ⟨a,r,m⟩ := h
  rw [First,←run_add,show E+(T-E)=T by omega]
  refine ⟨a,r,?_⟩
  intro j q
  rw [←run_add]
  exact m _ (by omega)

theorem replay {d : Bool} (l : E≤T) (u : 2≤s)
    (h : Machine (frame (Quad.Pulse.Beat.Toggle.Meet.force (frame x E) s d) (T-E))
       n (70*k+b.toNat) tail) :
    First (altered (run (receiver x n T) E) (site n T E s) d)
      (deadline T k-E) (b ^^ odd k) := by
  have e : ∀i≥(1:Int)-↑s,Quad.Pulse.Beat.Toggle.Meet.force (frame x E) s d i=frame x E i :=
    fun i l => if_neg (by omega)
  obtain ⟨z,f⟩ := preimage u e
  rw [←f,←Ruler.add,show E+(T-E)=T by omega] at h
  rw [←compare f]
  exact later (measured h) (by unfold deadline;omega)

end Output
end Rule30.LampStop.Carrier29.Rim
