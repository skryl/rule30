import Rule30.GridDelayOrderPath

/-!
A snapshot separates all signed differences at every sufficiently
late tick. The distinguishing interval was a common periodic field
at time zero and travels ever farther west. It has bounded length
for each word width.
-/
namespace Rule30.Grid.DelayWord.Order
open ForwardLoom ForwardLoom.Weave
open Ruler (frame)

def baseTime (n : Nat) := 699+37536*units n
def latest (n : Nat) := baseTime n+68*limit n+34
def readyAt (n : Nat) := 5*latest n+500000

def lo (n t : Nat) : Int :=
  ↑t-move n-49104*↑((t-baseTime n)/37774+1)
def hi (n t : Nat) : Int :=
  ↑t-move n-49104*↑((t-latest n)/37774)+75546

theorem fresh (n t : Nat) (h : readyAt n≤t) :
    hi n t< -move n ∧ hi n t-lo n t+1≤175000+90*↑(limit n) := by
  unfold lo hi
  unfold readyAt latest at *
  omega

theorem west (n : Nat) (a : Int) :
    ∃ T, ∀ t≥T, hi n t<a := by
  refine ⟨readyAt n+5*(-a).toNat,?_⟩
  intro t h
  unfold readyAt at h
  unfold hi move
  omega

theorem old (x y u v : Word) (h : x.length=y.length) (t : Nat)
    (a : readyAt x.length≤t) (r : Int) (b : r≤hi x.length t) : row x u r=row y v r := by
  have z := (fresh _ _ a).1
  rw [(common x u r).1 (by omega),(common y v r).1 (by rw [←h];omega)]

theorem range_score (x u : Word) (h : x.length=u.length) :
    baseTime x.length≤eta x u 0 ∧ eta x u 0≤latest x.length := by
  have a := (sum x u h).1
  have b := number_bound x
  have c : units x.length≤limit x.length+1 := by unfold units;omega
  unfold eta latest baseTime
  omega

theorem near (x u : Word) (h : x.length=u.length) (t : Nat) (a : readyAt x.length≤t) :
    ∃ j, t≤eta x u j ∧ eta x u j<t+37774 ∧
      lo x.length t≤Drift.ray j-move x.length+↑t ∧
      Drift.ray j-move x.length+↑t+75546≤hi x.length t := by
  have b := range_score x u h
  refine ⟨(t-eta x u 0+37773)/37774,?_⟩
  unfold readyAt at a
  unfold eta at b ⊢
  unfold lo hi Drift.ray
  omega

theorem arrival (x u : Word) (h : x.length=u.length) (j : Nat) :
    let r := Drift.ray j-move x.length
    (∀ t<eta x u j, frame (row x u) t r=(pair (17+t)).testBit 0) ∧
    frame (row x u) (eta x u j) r=false ∧ (pair (17+eta x u j)).testBit 0=true := by
  obtain ⟨a,b,c⟩ := (complete x u h j).first (native_blank x u _ (Int.le_refl _))
  obtain ⟨w,p,z⟩ := time x u h j
  rw [w,z] at a b
  rw [z] at c
  have f (t : Nat) : pair (17+offset (program (stage x u j))+t)=pair (17+t) := by
    unfold pair
    rw [show (17+offset (program (stage x u j))+t)%34=(17+t)%34 by omega]
  have m (t : Nat) : frame (row x u) t (Drift.ray j-move x.length)=
      frame (native x u) t (Drift.ray j) := by
    rw [row,frame,shifted,frame,
      show move x.length+(Drift.ray j-move x.length+↑t)=Drift.ray j+↑t by omega]
  simp only [m]
  exact ⟨fun t l => (a t l).trans (by rw [f]),b,by rw [←f];exact c⟩

def Same (a b : Row) (n t : Nat) :=
  ∀ i,lo n t≤i → i≤hi n t → run a t i=run b t i

theorem different (x y u v : Word) (h : x.length=y.length) (l : x.length=u.length)
    (r : y.length=v.length) (d : score0 x u<score0 y v)
    (t : Nat) (a : readyAt x.length≤t) : ¬Same (row x u) (row y v) x.length t := by
  obtain ⟨j,b,c,p,q⟩ := near x u l t a
  have e : eta x u j<eta y v j := by unfold eta;rw [h];omega
  have f := arrival x u l j
  have g := (arrival y v r j).1 _ e
  rw [←h,f.2.2] at g
  intro eq
  have z : frame (row x u) (eta x u j) (Drift.ray j-move x.length)=
      frame (row y v) (eta x u j) (Drift.ray j-move x.length) := by
    rw [frame,frame,show eta x u j=t+(eta x u j-t) by omega,run_add,run_add]
    apply light_cone
    intro i s w
    exact eq _ (by omega) (by omega)
  exact Bool.false_ne_true (f.2.1.symm.trans (z.trans g))

/-- A single simultaneous query suffices for the full lower bound. -/
theorem retained (x y u : Word) (h : x.length=y.length) (l : x.length=u.length)
    (t : Nat) (a : readyAt x.length≤t) (e : Same (row x u) (row y u) x.length t) :
    x=y := by
  have r := h.symm.trans l
  have p := (sum x u l).1
  have q := (sum y u r).1
  rw [←h] at q
  rcases Nat.lt_trichotomy (score0 x u) (score0 y u) with z|z|z
  · exact False.elim (different x y u u h l r z t a e)
  · exact (number_injective h).mp (by omega)
  have b := different y x u u h.symm r l z t (by rwa [←h])
  rw [←h] at b
  exact False.elim (b fun i lo hi => (e i lo hi).symm)

end Rule30.Grid.DelayWord.Order
