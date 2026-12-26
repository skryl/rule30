import Rule30.GridRevisitMajorityHigherScanStripe

/-! On the original weighted board a sufficiently late first break
cannot feed either emitted site straight into an alternating strip.
This excludes only the direct interface at the emission tick. -/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 4900000
set_option Elab.async false
attribute [local irreducible] Rule30.run

namespace Higher.Lever.Sweep.Patch

variable {k m l : Nat} {w : List Nat} {a : Tape}

theorem regular (b : a 0=false) (h : value w a=power k (2*m+1)) (e : index k<l)
    (s : Nat) (u : 2≤s) (v : s≤index k/2+1) :
    read (run (board w l a) (arrival w a+s)) (place w a-↑s)=(false,odd s) := by
  have r := ready w a
  rw [b,h] at r
  have g := (fire r).1
  have d := rhythm (t:=s-2) r (fun i z => g i (by omega))
  have f : odd (s-2)=odd s := by unfold odd;rw [show (s-2)%2=s%2 by omega]
  rw [show s-2+2=s by omega,f] at d
  rw [atSite _ _ (by omega),h]
  exact d

theorem obstruction (b : a 0=false) (h : value w a=power k (2*m+1)) (e : index k<l)
    (u : 6≤index k) :
    fires w l a (index k/2+1) ∧
    Blocked (run (board w l a) (arrival w a+(index k/2+2)))
      (place w a-↑(index k/2+2:Nat)) := by
  refine ⟨(interrupt w a b h e).2,?_⟩
  rw [run_add]
  apply wake (t:=index k/2+1) (by omega)
  intro s d f
  rw [←run_add]
  exact regular b h e s d f

theorem noStrip (b : a 0=false) (h : value w a=power k (2*m+1)) (e : index k<l)
    (u : 6≤index k) (z : Int) :
    let y := run (board w l a) (arrival w a+(index k/2+2))
    let p := place w a-↑(index k/2+2:Nat)
    ∀j : Int,j≤p+1 → p+4≤z → ¬∀i : Int,j<i → i≤z → y i=decide ((i-z)%2=0) := by
  dsimp only
  intro j v g c
  apply (obstruction b h e u).2.excludes z
  exact fun i a b => c i (by omega) (by omega)

end Higher.Lever.Sweep.Patch
end Rule30.Grid.Revisit.Majority
