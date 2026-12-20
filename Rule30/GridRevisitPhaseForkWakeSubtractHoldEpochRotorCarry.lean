import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRotorTower

/-!
Causal test for an arbitrary adjacent pair of higher stages. At the
midpoint of a carry, restore exactly the intermediate band of lower
rays from its preceding phase. This leaves the destination untouched,
along with all rays east of the sender. After the second half, the
destination holds instead of toggling. No intervention is part of
a normal run.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Tower
open LampStop.Octave.Half.Band (Idle)
open Arithmetic (Tape Agree)
open TrackSpool.Quotient.Delay
open Ruler (frame)
set_option maxHeartbeats 2000000

def reset (a : Tower) (j : Int) (i : Nat) (x y : Row) : Row := fun p =>
  if a.site j (i+1)<p ∧ p≤a.site j i then x p else y p

variable {a : Tower} {x y : Row} {j : Int} {k : Nat}

theorem intact (a : Tower) (j : Int) (i : Nat) (x y : Row) (p : Int)
    (l : p≤a.site j (i+1) ∨ a.site j i<p) : a.reset j i x y p=y p := by
  rw [reset,if_neg (by omega)]

theorem source (a : Tower) (j : Int) (i : Nat) (x y : Row) :
    a.reset j i x y (a.site j i)=x (a.site j i) := by
  have := a.grows i
  rw [reset,if_pos (by unfold site;omega)]

theorem lower (i : Nat)
    (e : Agree (a.tap i) (Time.west y j) (Time.west x j)) :
    Agree (a.tap (i+1)) (Time.west (a.reset j i x y) j) (Time.west x j) := by
  intro u h
  rw [Time.west,Time.west,reset]
  split
  · rfl
  · rename_i b
    exact e u (by unfold site at b;omega)

theorem On.wait (h : a.On x j k) (m n : Nat) (l : m+n≤k) :
    Idle free (frame x (272*m)) j (272*n) := by
  intro t d
  obtain ⟨q,g,e⟩ := h.1 (272*m+t) (by omega)
  rw [Ruler.add] at g
  refine ⟨q,g,?_⟩
  rw [e,free,Switch.drive,Switch.drive,if_pos rfl,if_pos rfl,Table.clock,Table.clock,
    show (25+(272*m+t))%68=(25+t)%68 by omega]

theorem On.altered (h : a.On x j k) (m n i : Nat) (z : Row) (l : m+n≤k) :
    Idle free (a.reset j i z (frame x (272*m))) j (272*n) := by
  intro t d
  obtain ⟨q,g,e⟩ := h.wait m n l t d
  refine ⟨q,?_,e⟩
  intro u f
  rw [Ruler.same (x:=a.reset j i z (frame x (272*m))) (y:=frame x (272*m)) (a:=j)
    (fun p b => a.intact j i z _ _ (by unfold site;omega)) t _ (by omega)]
  exact g u f

private theorem cancel {u v : Row} {i : Nat}
    (hu : Idle free u j (272*2^i))
    (he : Idle free (a.reset j i u v) j (272*2^i))
    (w : Agree (a.tap i) (Time.west v j) (Time.west u j))
    (g : frame u (272*2^i)=v) :
    frame (a.reset j i u v) (272*2^i) (a.site j (i+1))=u (a.site j (i+1)) := by
  have d := law free (272*2^i) _ _ _ (lower i w)
  rw [←Delay.physical he,←Delay.physical hu,g] at d
  simp only [Time.west] at d
  rw [a.intact _ _ _ _ _ (Or.inl (by unfold site;omega))] at d
  exact (by decide : ∀u v w : Bool,(u ^^ v)=(v ^^ w) → u=w) _ _ _ d

theorem On.carry (h : a.On x j k) (m i : Nat) (l : m+2^(i+1)≤k) :
    let u := frame x (272*m)
    let v := frame x (272*(m+2^i))
    let w := frame x (272*(m+2^(i+1)))
    let y := a.reset j i u v
    let p := a.site j i
    let q := a.site j (i+1)
    v p=(!u p) ∧ y p=u p ∧ y q=v q ∧
    w q=(!u q) ∧ frame y (272*2^i) q=u q := by
  have b : m+2^i+2^i≤k := by rw [Nat.pow_succ] at l;omega
  have p : m+2^i≤k := Nat.le_trans (Nat.le_add_right _ _) b
  refine ⟨h.bit m i p,a.source _ _ _ _,a.intact _ _ _ _ _ (Or.inl (by omega)),
    h.bit m (i+1) l,?_⟩
  apply cancel (h.wait m (2^i) p) (h.altered _ _ _ _ b)
  · rw [h.orbit _ p,h.orbit _ (Nat.le_trans (Nat.le_add_right _ _) p)]
    exact a.prior m i
  rw [←Ruler.add,Nat.mul_add]

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Tower
