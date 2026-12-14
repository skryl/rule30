import Rule30.TransitPostPlace

/-!
The incoming bit and a stored bit form a new control. Its next
Rule 30 action is on an independently specified register. This
version uses a physical target of either parity, even when its old
value is zero. The controller has no dependency on the remaining
incoming suffix at the time of these writes.
-/
namespace Rule30.Transit.Post
open Ruler (frame)
open Arithmetic (Tape Agree)

def datum (n i : Nat) (c : Bool) := phase n i (fun _ => c) 0
def baseRow (n i : Nat) (c : Bool) := send n i (datum n i c) false (fun _ => false)
def layout (n i : Nat) (c : Bool) (w : Tape) (m : Nat) :=
  place (baseRow n i c) (stage n i) (ray i) w m
def circuit (n i : Nat) (c : Bool) (w : Tape) (m : Nat) :=
  custom n i (datum n i c) (layout n i c w m)

variable {n : Nat} (i : Nat) (c : Bool) (w : Tape) (m : Nat) (b : Bool) (x : Row)

theorem circuit.test (n i : Nat) (c : Bool) (w : Tape) (m : Nat) :
    circuit n i c w m false (fun _ => false)=layout n i c w m := by
  funext j
  rw [circuit,custom]
  split
  · rfl
  next g => exact (place.outside _ _ _ _ _ _ (Or.inr (by omega))).symm

theorem circuit.data (le : 2≤n) (even : n%2=0) :
    Agree m (cells (circuit n i c w m b x) (stage n i) (ray i)) w := by
  have eq := place.correct (baseRow n i c) (stage n i) (ray i) w m
  intro j lt
  have e := custom.same le even i (datum n i c) (layout n i c w m) b false x
    (fun _ => false) (stage n i) (Nat.le_refl _) (ray i-1-j) (by omega)
  rw [← circuit,circuit.test] at e
  exact e.trans (eq j lt)

theorem circuit.independent (n : Nat) (d : Bool) (y : Row) (j : Int) (hi : j<13+2*n) :
    circuit n i c w m b x j=circuit n i c w m d y j := by
  rw [circuit,custom,custom]
  split
  · rfl
  exact packet.same _ _ _ _ _ _ _ _ _ hi

theorem circuit.finite {u : Int} (right : ∀ j, u<j → x j=false) (n : Nat) :
    let y := circuit n i c w m b x
    (∀ j, j<min (ray i-m) (14-2*datum n i c) → y j=false) ∧
      ∀ j, max ((16:Int)+2*n) (17+2*n+u)<j → y j=false := by
  have a := below i
  constructor
  · intro j l
    rw [circuit,custom,if_pos (by omega),layout,place.outside _ _ _ _ _ _ (Or.inl (by omega))]
    exact load.left _ _ _ (by omega)
  intro j l
  rw [circuit,custom,if_neg (by omega),send,load,if_neg (by omega),packet,
    if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),right _ (by omega)]

theorem circuit.gate (le : 4≤n) (even : n%2=0) (wide : 2≤m) :
    let y := circuit n i c w m b x
    let t := stage n i
    let j := ray i
    let v := c ^^ b
    frame y n j=c ∧ frame y t j=v ∧
      Agree m (cells y t j) w ∧
      frame y (t+1) (j-2)=(w 1 ^^ (w 0 || v)) ∧
      frame y (t+1) (j-1)=(w 0 ^^ (v || (b || side i))) := by
  let y := circuit n i c w m b x
  let t := stage n i
  let j := ray i
  have a (t : Nat) (p : Int) (l : j≤p) :
      frame y t p=frame (board n i (fun _ => c) 0 b x) t p :=
    custom.above _ _ _ _ _ _ _ _ l
  obtain ⟨r,u,v,_⟩ := address le even i (fun _ => c) 0 b x
  have z : frame y t j=(c ^^ b) := (a _ j (Int.le_refl _)).trans u
  have d := circuit.data i c w m b x (by omega : 2≤n) even
  have f : frame y t (j-1)=w 0 := by
    have h := d 0 (by omega)
    simpa only [cells,Int.ofNat_zero,Int.sub_zero] using h
  have g : frame y t (j-2)=w 1 := by
    have h := d 1 (by omega)
    rw [cells,show ray i-1-↑(1:Nat)=ray i-2 by omega] at h
    exact h
  refine ⟨(a n j (Int.le_refl _)).trans (r 0 (by decide)),z,d,?_,?_⟩
  · change frame y (t+1) (j-2)=_
    rw [West.tick,g,show j-2+1=j-1 by omega,f,Int.sub_add_cancel,z]
    rfl
  change frame y (t+1) (j-1)=_
  rw [West.tick,f,Int.sub_add_cancel,z,show j-1+2=j+1 by omega,a _ _ (by omega),v]
  rfl

end Rule30.Transit.Post
