import Rule30.BobbinLanesSeparate

/-!
For a fixed operation schedule, eight nominal starts produce at
most six distinct all-tick alarm profiles. All six occur under the
same periodic schedule, with first reports on turns 0 through 5.
-/
namespace Rule30.ForwardLoom.Bobbin.Lanes
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000

def group (i : Value) : Nat := [0,1,2,3,4,5,3,1][i.val]!
def Profile (x y : Row) := ∀ t,detector.fires (run x t) ↔ detector.fires (run y t)

variable {x y : Row} {p q : Program} {n m : Nat} {i s : Value}

theorem groups (i s : Value) :
    group i<6 ∧ (group i=group s →
      (i=4 ↔ s=4) ∧ ∀ b : Bool,Station.next b i=Station.next b s) := by
  decide +revert +kernel

theorem merged (e : ∀ k,p (n+k)=q (m+k)) (a : group i=group s) (k : Nat) :
    state (maps p) n i (k+1)=state (maps q) m s (k+1) := by
  induction k with
  | zero =>
    rw [state,state,state,state,maps,maps,e]
    exact ((groups _ _).2 a).2 _
  | succ k ih =>
    rw [state,ih]
    conv => rhs;rw [state]
    rw [maps,maps,e]

theorem profile (g : Station.Ready x p n i) (h : Station.Ready y q m s)
    (e : ∀ k,p (n+k)=q (m+k)) (a : group i=group s) : Profile x y := by
  intro t
  rw [g.spatial,h.spatial]
  apply exists_congr
  intro k
  cases k with
  | zero => exact and_congr_right fun _ => ((groups _ _).2 a).1
  | succ k => rw [merged e a]

def copy : Program := fun _ => true
def pick (d : Fin 6) : Value := [4,2,0,1,3,5][d.val]!
def exampleRow (d : Fin 6) := pack (deck copy 0) (pick d)

private theorem early (d k : Fin 6) :
    state (maps copy) 0 (pick d) k.val=4 ↔ d.val≤k.val := by
  decide +revert +kernel

theorem distinctDate (d : Fin 6) (k : Nat) :
    state (maps copy) 0 (pick d) k=4 ↔ d.val≤k := by
  by_cases l : k<6
  · exact early d ⟨k,l⟩
  have h : state (maps copy) 0 (pick d) 5=4 := (early d 5).mpr (by
    change d.val≤5
    omega)
  have a : ∀ u,state (maps copy) 0 (pick d) (5+u)=4 := by
    intro u
    induction u with
    | zero => exact h
    | succ u ih => rw [←Nat.add_assoc,state,ih];rfl
  exact iff_of_true (by rw [show k=5+(k-5) by omega];exact a _) (by omega)

theorem examples (d : Fin 6) (t : Nat) :
    detector.fires (run (exampleRow d) t) ↔ ∃ k,t=anchor k ∧ d.val≤k := by
  have g : Station.Ready (exampleRow d) copy 0 (pick d) := Station.initial _ _
  simp only [g.spatial,distinctDate]

theorem sharp (a b : Fin 6) : Profile (exampleRow a) (exampleRow b) ↔ a=b := by
  constructor
  · intro h
    have f := (h (anchor a.val)).mp ((examples _ _).mpr ⟨_,rfl,Nat.le_refl _⟩)
    have g := (h (anchor b.val)).mpr ((examples _ _).mpr ⟨_,rfl,Nat.le_refl _⟩)
    obtain ⟨k,u,w⟩ := (examples _ _).mp f
    obtain ⟨j,v,z⟩ := (examples _ _).mp g
    apply Fin.ext
    unfold anchor period at *
    omega
  rintro rfl _
  exact Iff.rfl

end Rule30.ForwardLoom.Bobbin.Lanes
