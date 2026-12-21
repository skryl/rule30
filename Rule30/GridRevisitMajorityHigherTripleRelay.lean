import Rule30.GridRevisitMajorityHigherTripleFront
import Rule30.GridRevisitMajorityHigherTripleBoard

/-!
Absolute sites 0 and 1 receive the failed transition. The data-dependent
launch time cancels from this arrival schedule. Append any number of
independent literal cells without changing the original valuation test,
its arithmetic, or any selected count digit in the retained prefix.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Lever.Sweep.Patch
open RingScan (Tape)
open ForwardLoom.Bobbin.Relay.Shadow.Control (drop)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Crystal.Dial (monotone)
open Rule30.Selector.Weighted (site contained)
set_option Elab.async false
set_option maxHeartbeats 1000000

/-- The observation time assigned to a candidate digit, without looking at the inputs. -/
def station (w : List Nat) (k : Nat) := port 0 w+13+index k
def nextRay (w : List Nat) (l : Nat) := port 0 w+14+l
def extended (w : List Nat) (l : Nat) (a : Tape) (s : Nat) (v : Tape) :=
  Triple.append (board w l a) (nextRay w l) s v

def observe (w : List Nat) (l : Nat) (a : Tape) (s : Nat) (v : Tape) (j : Nat) :=
  run (extended w l a s v) (due w a j) (↑(due w a j)-↑(ray (port 0 w) j))

variable {w : List Nat} {l s j k m : Nat} {a v : Tape}

theorem preserved (w : List Nat) (a v : Tape) (s : Nat) (h : j≤l) :
    observe w l a s v j=see w l a j :=
  Triple.unchanged _ _ _ _ _ _ (by unfold nextRay ray;omega)

theorem code (w : List Nat) (a c v z : Tape) (s t : Nat) (h : a 0=c 0) (e : index k≤l) :
    (∀j<k,observe w l a s v (index j)=observe w l c t z (index j)) ↔
      value w a%2^k=value w c%2^k := by
  rw [←compare w a c h e]
  have f (j : Nat) (r : j<k) : index j≤l := by
    have d : index j<index k := by
      exact monotone source r
    omega
  constructor <;> intro q j g
  · rw [←preserved w a v s (f j g),←preserved w c z t (f j g),q j g]
  rw [preserved w a v s (f j g),preserved w c z t (f j g),q j g]

theorem extension (w : List Nat) (l : Nat) (a v : Tape) (s : Nat)
    (p : Int) (h : p≤ -↑(nextRay w l+s:Nat) ∨ 0<p) :
    extended w l a s v p=false := by
  rw [extended,Triple.append,if_neg (by omega)]
  apply exterior
  unfold nextRay port at h
  unfold extent radius
  omega

theorem operand (w : List Nat) (l : Nat) (a v : Tape) (h : j<s) :
    extended w l a s v (-↑(nextRay w l+j:Nat))=v j := Triple.pin _ _ _ h

theorem input (w : List Nat) (l : Nat) (a v : Tape) (s : Nat) (h : j<w.length+1) :
    extended w l a s v (site (weights 0 w) j)=a j := by
  have f := contained (weights 0 w) (j:=j) (by simpa [weights] using h)
  rw [extended,Triple.append,if_neg (by unfold nextRay port;omega),raw _ _ _ h]

theorem connected (b : a 0=false) (h : value w a=power k (2*m+1)) (r : index k+2≤l)
    (s : Nat) (v : Tape) :
    Triple.Original (run (extended w l a s v) (arrival w a)) (entry w a) (index k)
      true (memoryAt w a (index k+1)) (memoryAt w a (index k+2)) := by
  have g := triple b h r
  rw [show odd (2*m+1)=true by simp [odd,Nat.add_mod]] at g
  have e (i : Int) (u : entry w a-3-↑(index k)≤i) :
      run (extended w l a s v) (arrival w a) i=rowAt w l a i :=
    Triple.unchanged _ _ _ _ _ _ (by unfold entry place at u;unfold nextRay;omega)
  exact ⟨(e _ (by omega)).trans g.lead,(e _ (by omega)).trans g.idle,
    (e _ (by omega)).trans g.first,(e _ (by omega)).trans g.second,
    fun j f => (e _ (by omega)).trans (g.clear _ f),
    (e _ (by omega)).trans g.one,(e _ (by omega)).trans g.two,(e _ (by omega)).trans g.three⟩

theorem latency (w : List Nat) (a : Tape) (k : Nat) :
    fireTime w a k≤station w k ∧ station w k=2236+534*w.length+608*w.sum+index k := by
  have z := size w 0
  have g : value w a≤w.sum := Selector.Weighted.Timer.limited w (drop a 1)
  unfold extent radius at z
  unfold fireTime arrival station Sweep.beginAt port
  omega

theorem arrivalAt (b : a 0=false) (h : value w a=power k (2*m+1)) (r : index k+2≤l)
    (s : Nat) (v : Tape) :
    Triple.Arrival (extended w l a s v) (fireTime w a k) (whereAt w a k)
      (Triple.originalBit (index k) false) (station w k) :=
  (connected b h r s v).atStation (skip k)
    (by unfold entry place station;omega) (latency w a k).1

theorem fixedSites (b : a 0=false) (h : value w a=power k (2*m+1)) (r : index k+2≤l)
    (s : Nat) (v : Tape) :
    let x := extended w l a s v
    let t := fireTime w a k
    let u := station w k
    let y := Triple.put (run x t) (whereAt w a k) (Triple.originalBit (index k) false)
    (∀j,t+j<u → run x (t+j) 0=run y j 0) ∧
      Rightmost (run x u) (run y (u-t)) 0 ∧
      Rightmost (run x (u+1)) (run y (u-t+1)) 1 := (arrivalAt b h r s v).receiver

end Rule30.Grid.Revisit.Majority.Higher.Lever.Sweep.Patch
