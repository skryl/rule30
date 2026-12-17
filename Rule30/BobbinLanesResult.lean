import Rule30.BobbinLanesBound

/-!
Implications for extending the stationary six-site controller.
One of six initial classes and k raw western cells decide every
alarm outcome when the far west is fixed. Unbounded first reports
force genuinely different instructions arbitrarily far to the west.
-/
namespace Rule30.ForwardLoom.Bobbin.Lanes
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000

variable {α : Type} {rows : α → Row} {ops : α → Program} {pos : α → Nat} {starts : α → Value}

theorem tableBound (k : Nat)
    (u : ∀ a b,physical k (rows a)=physical k (rows b) → Profile (rows a) (rows b)) :
    ∃ mask<2^(6*2^k),∀ a,
      mask.testBit (physical k (rows a))=true ↔ detector.eventually (rows a) := by
  classical
  let d : Nat → Bool := fun j => decide (∃ a,physical k (rows a)=j ∧ detector.eventually (rows a))
  refine ⟨Plan.Packed.pack d (6*2^k),Plan.Packed.pack_lt _ _,?_⟩
  intro a
  have z : physical k (rows a)<6*2^k := size k _ _
  rw [Plan.Packed.pack_bit,decide_eq_true z,Bool.true_and]
  unfold d
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨b,l,t,h⟩
    exact ⟨_,(u b a l _).mp h⟩
  exact fun h => ⟨_,rfl,h⟩

theorem lookup (k : Nat) (g : ∀ a,Station.Ready (rows a) (ops a) (pos a) (starts a))
    (w : ∀ a b,∀ j : Int,j< -↑(extent k) → rows a j=rows b j) :
    ∃ mask<2^(6*2^k),∀ a,
      mask.testBit (physical k (rows a))=true ↔ detector.eventually (rows a) := by
  apply tableBound k
  intro a b h
  rw [raw _ (g a),raw _ (g b)] at h
  exact finitePatch (g a) (g b) h (w _ _)

def Late (rows : α → Row) :=
  ∀ T,∃ a,detector.eventually (rows a) ∧ ¬detector.fires (run (rows a) (anchor T))

theorem unbounded (g : ∀ a,Station.Ready (rows a) (ops a) (pos a) (starts a))
    (z : Late rows) (k : Nat) :
    ∃ a b j,k≤j ∧ group (starts a)=group (starts b) ∧
      Common (ops a) (ops b) (pos a) (pos b) j ∧
      ops a (pos a+j)≠ops b (pos b+j) ∧ rows a (pole j)≠rows b (pole j) ∧
      (∀ r,pole j<r → r<0 → rows a r=rows b r) ∧ ¬Profile (rows a) (rows b) := by
  have d : ∃ a b,physical k (rows a)=physical k (rows b) ∧ ¬Profile (rows a) (rows b) := by
    apply Classical.byContradiction
    intro f
    have u : ∀ a b,physical k (rows a)=physical k (rows b) → Profile (rows a) (rows b) :=
      fun a b l => Classical.byContradiction fun q => f ⟨a,b,l,q⟩
    obtain ⟨T,h⟩ := uniform g u
    obtain ⟨a,e,s⟩ := z T
    exact s ((h a).mp e)
  obtain ⟨a,b,h,q⟩ := d
  rw [raw _ (g a),raw _ (g b)] at h
  obtain ⟨v,s⟩ := agreement (g a) (g b) h
  have e : ∃ j,ops a (pos a+j)≠ops b (pos b+j) := by
    apply Classical.byContradiction
    intro f
    exact q (profile (g a) (g b) (fun j => Decidable.byContradiction fun l => f ⟨j,l⟩) v)
  obtain ⟨u,m⟩ := e
  obtain ⟨j,_,r,f⟩ := mismatch m
  obtain ⟨p,w⟩ := firstDifference (g a) (g b) r f
  exact ⟨a,b,j,by apply Decidable.byContradiction;intro l;exact f (s _ (by omega)),
    v,r,f,p,w,q⟩

end Rule30.ForwardLoom.Bobbin.Lanes
