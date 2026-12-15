import Rule30.TwoColumnBlind

/-! A running zero of Y bounds the entire preceding segment:
Y never exceeded its starting value plus the number of labels.
The height bound on X then gives a clock by counting states. -/
namespace Rule30.Two.Column.Path.Blind
open Reach
open Ray (Table State)
open Route (swapped exchange swapped_run)
variable {m : Nat} {p : Table m} {s : State m} {h i j t b : Nat}

theorem peak (f : blind p) (a : First.atStep p s h) (l : t<h)
    (z : (stateAt p s t).y=0) (e : i≤t) : (stateAt p s i).y≤s.y+(m+1) := by
  have r := Height.peak (swapped p) (exchange s) i s.y (Nat.le_refl _) (Paths.labels m)
    Config.pc (fun _ _ _ => Pool.label_mem _) (by
      intro j k u v _ _ w g
      simp only [swapped_run] at w g ⊢
      exact falls f a l z u (by omega) w g)
  rw [swapped_run,Paths.labels,List.length_ofFn] at r
  exact r

def rangeY (m b : Nat) := b+(m+1)
def rangeX (m b : Nat) := b+(m+1)*rangeY m b

theorem ranges (f : blind p) (a : First.atStep p s h) (v : covers s b)
    (l : t<h) (z : (stateAt p s t).y=0) (e : i≤t) :
    (stateAt p s i).x<rangeX m b ∧ (stateAt p s i).y<rangeY m b := by
  have y (j : Nat) (r : j≤t) : (stateAt p s j).y<rangeY m b := by
    have u := peak f a l z r
    have := v.2
    unfold rangeY
    omega
  have x := Height.limit a (t:=i) (by omega) s.x 0 (rangeY m b) (Nat.le_refl _)
    (fun j k _ => ⟨Nat.zero_le _,by simpa using y j (by omega)⟩)
  have := v.1
  exact ⟨by unfold rangeX;omega,y _ e⟩

def budget (m b : Nat) := (m+1)*rangeX m b*rangeY m b

theorem before (f : blind p) (a : First.atStep p s h) (v : covers s b)
    (l : t<h) (z : (stateAt p s t).y=0) : t<budget m b := by
  let data := Pool.cross (Height.domain m (rangeX m b)) (List.range (rangeY m b)) Prod.mk
  let key := fun i => let r := stateAt p s i; ((r.pc,r.x),r.y)
  have u : t+1≤data.length := by
    apply Height.size _ key
    · intro i e
      have k := ranges f a v l z (i:=i) (by omega)
      exact Pool.cross_mem _ (Height.contains _ k.1) (List.mem_range.mpr k.2)
    intro i j e r w
    simp only [key,Prod.mk.injEq] at w
    apply Height.distinct a e (by omega)
    calc
      _ = Config.mk (stateAt p s i).pc (stateAt p s i).x (stateAt p s i).y := rfl
      _ = _ := by rw [w.1.1,w.1.2,w.2]
  rw [show data.length=budget m b by
    simp only [data,Pool.cross_len,Height.volume,List.length_range,budget]] at u
  exact u

end Rule30.Two.Column.Path.Blind
