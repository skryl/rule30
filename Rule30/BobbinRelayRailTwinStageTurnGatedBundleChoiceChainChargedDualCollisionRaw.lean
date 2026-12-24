import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualCollisionPlate

/-!
Direct physical observations of the two guard outputs for arbitrary
payment scans on whole charged rows. The underlying unary ray and its
terminal companion are never queried by these two lanes.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

namespace Dual

namespace Collision

open Flow.Paths (Point tap)
variable {f : Tape → Tape} {n B i j k : Nat}

def slotAt (u : Flow.Program) (r k : Nat) : Point :=
  (Flow.elapsed u r+780+15*k,Flow.distance u r+1120)

def guardRay (p : Point) := Flow.Paths.join p (15,13)
def near (p : Point) := Flow.Paths.join p (15,14)
def far (p : Point) := Flow.Paths.join p (15,15)

theorem pairAt (p : Supports f n B i j) (u : Flow.Program) (r : Nat)
    (l : k≤credit (i+Flow.earned u j r) (Flow.state u j r)) :
    let y := Flow.row f n B j u
    let z := k==credit (i+Flow.earned u j r) (Flow.state u j r)
    let a := Flow.state u j r != 0
    tap y (guardRay (slotAt u r k))=false ∧
    tap y (near (slotAt u r k))=(!(a && z)) ∧
    tap y (far (slotAt u r k))=(!(!a && z)) := by
  obtain ⟨g,C,v,h⟩ := Flow.walk p u r
  obtain ⟨r₀,s,t⟩ := synchronized v (Flow.after u r) l
  rw [←h,←steps_add,←run_eq] at r₀ s t
  dsimp only [atTime,Cascade.frame] at r₀ s t
  dsimp only [Flow.row,tap,guardRay,near,far,slotAt,Flow.Paths.join]
  rw [Double.translate,Double.translate,Double.translate]
  constructor
  · rw [←r₀];congr 1 <;> omega
  constructor
  · rw [←s];congr 1 <;> omega
  rw [←t];congr 1 <;> omega

variable {M : Machine} {G : Nat} {x : Row}

theorem position (h : Room M G) (i a t : Nat) :
    probe G M.d a (i%M.d) i t =
      slotAt (stock M G) (revision G M.d i) (date G M.d a (i%M.d) i t) := by
  obtain ⟨u,v⟩ := Tag.Return.Needle.vacant (room h.1) (width M)
    (step M.d*i+1) _ (phase h i)
  dsimp only [probe,watch,output,Flow.Paths.join,Tag.Return.Needle.entry,
    Tag.Return.Needle.slab,Tag.Return.Needle.stamp,slotAt,revision,stock,date]
  rw [u,v]
  apply Prod.ext <;> dsimp <;> omega

theorem fired (h : Room M G) (f : Live x M G i) (l : k≤count M i) :
    let p := probe G M.d (line M i).a (i%M.d) i k
    let z := k==count M i
    let a := sign M i
    tap x (guardRay p)=false ∧ tap x (near p)=(!(a && z)) ∧ tap x (far p)=(!(!a && z)) := by
  obtain ⟨u,m,B,v,rfl⟩ := f
  have b := Nat.mul_le_mul_left M.d l
  obtain ⟨a,s⟩ := center h i
  have r := pairAt (k:=date G M.d (line M i).a (i%M.d) i k)
    v (stock M G) (revision G M.d i) (by rw [s];unfold date;omega)
  have e : (date G M.d (line M i).a (i%M.d) i k==
      date G M.d (line M i).a (i%M.d) i (count M i))=(k==count M i) := by
    apply Bool.eq_iff_iff.mpr
    simp only [date,beq_iff_eq,Nat.add_left_cancel_iff]
    exact ⟨Nat.eq_of_mul_eq_mul_left M.pos,fun g => by rw [g]⟩
  dsimp only at r ⊢
  rw [s,e,a] at r
  rw [position h]
  exact r

end Collision

end Dual

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
