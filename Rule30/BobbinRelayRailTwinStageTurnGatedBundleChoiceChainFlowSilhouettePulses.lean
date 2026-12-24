import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouetteBank

/-! All three raw gate families of the signed machine agree. The physical sign is read at a fixed distance from the crossing, even when the preceding magnitude bits coincide. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Comparison
open Two.Residue Flow.Silhouette
open Flow.Paths (Point tap)
open Tag.Return.Needle (stamp entry)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {M : Machine} {G i k z n : Nat} {x : Row}

theorem slotBits (h : Fits M G) (g : Live x M G i)
    (l : z≤factor G*i+G*k) :
    model M G i (stamp G k z)=tap x (stamp G k z) := by
  have v := ((same h g) (Tag.Return.start G k)).1
  obtain ⟨a,b⟩ := Tag.Return.boundary (room h) (width M) k
  have w := (Tag.Return.every (room h) (width M) k).2.1
  unfold stock at v
  rw [w] at v
  have e := v z l
  unfold firstPoint at e
  rw [a,b] at e
  exact e

theorem middleBits (h : Fits M G) (g : Live x M G i)
    (l : z≤factor G*i+(G*k+(record M (k%(2*M.d))+1))) :
    model M G i (entry G k z)=tap x (entry G k z) := by
  have v := ((same h g) (Tag.Return.start G k+G)).1
  obtain ⟨a,b⟩ := Tag.Return.center (room h) (width M) k
  have w := (Tag.Return.middle (room h) (width M) k).2.1
  unfold stock at v
  rw [w] at v
  have e := v z l
  unfold firstPoint at e
  rw [a,b] at e
  have p : entry G k z=(30840*(G*k)+15990*G+15*z,45279*(G*k)+23483*G) := by
    rw [entry,stamp,Flow.Paths.join,Tag.Return.Needle.slab]
    apply Prod.ext <;> dsimp <;> omega
  rw [p]
  exact e

theorem triggers (h : Fits M G) (g : Live x M G i) (l : k≤i) :
    model M G i (test G k)=tap x (test G k) := by
  have a := Nat.mul_le_mul_left (factor G) l
  rw [test]
  exact slotBits h g (by rw [Charged.rate];omega)

theorem issues (h : Fits M G) (g : Live x M G i) (l : z≤opcode M i+1) :
    model M G i (code G i z)=tap x (code G i z) := by
  rw [code]
  exact middleBits h g (by rw [(paired M i).1,Charged.rate];omega)

theorem points (h : Dual.Room M G) (i a n : Nat) :
    let r := i%M.d
    let j := Dual.revision G M.d i
    let z := Dual.date G M.d a r i n
    creditPoint (stock M G) j z=Dual.probe G M.d a r i n ∧
    signedPoint (stock M G) j z=Dual.flag G M.d a r i n := by
  obtain ⟨v,w⟩ := Tag.Return.Needle.vacant (room h.1) (width M)
    (step M.d*i+1) _ (Dual.phase h i)
  dsimp only [Dual.probe,Dual.flag,Dual.watch,Dual.second,output,Flow.Paths.join,
    entry,Tag.Return.Needle.slab,stamp,creditPoint,signedPoint,Dual.revision,stock,Dual.date]
  rw [v,w]
  constructor <;> apply Prod.ext <;> dsimp <;> omega

theorem checks (h : Dual.Room M G) (g : Live x M G i) :
    let a := (line M i).a
    let r := i%M.d
    (∀n≤Dual.count M i,model M G i (Dual.probe G M.d a r i n)=
      tap x (Dual.probe G M.d a r i n)) ∧
    model M G i (Dual.flag G M.d a r i (Dual.count M i))=
      tap x (Dual.flag G M.d a r i (Dual.count M i)) := by
  dsimp only
  obtain ⟨v,w⟩ := ((same h.1 g) (Dual.revision G M.d i)).2
  rw [(Dual.center h i).2] at v w
  constructor
  · intro n l
    rw [←(points h i _ n).1]
    exact v _ (by have := Nat.mul_le_mul_left M.d l;unfold Dual.date;omega)
  rw [←(points h i _ _).2]
  exact w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Comparison
