import Rule30.LampStopBorrowToggleContactOctetFieldDigits
import Rule30.TransitWakeCarry

/-!
The successive digits on the controller orbit implement a carry
hierarchy. At any depth the generated operation on the next pair
must change within one cycle, even at the original controller beat.
The alternate visit has the same rays above the previous digit.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field
open Ruler (frame)
open Ruler.Tapped.Flow (Digital)
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 7000

noncomputable def group (d : Bool) (i k r : Nat) := bank d (2^i*k) (i+r)

theorem ticking (d : Bool) (i : Nat) : Digital (group d i) := by
  intro r k
  rw [group,group,Nat.mul_add,←Nat.pow_add]
  exact digital d _ _

theorem carry (d : Bool) (i : Nat) :
    ∃u l r z,∀k,
      let f := group d i
      f (k+1) 0= !f k 0 ∧
      f (k+1) 1=(f k 1 ^^ f k 0 ^^ u) ∧
      f (k+1) 2=(f k 2 ^^ (z ^^ ((f k 0 ^^ l) && (f k 1 ^^ r)))) := by
  obtain ⟨l,r,z,a⟩ := Transit.Wake.and_gate (ticking d i)
  exact ⟨Transit.Wake.mask (group d i),l,r,z,fun k=>
    ⟨ticking d i 0 k,Transit.Wake.carry (ticking d i) k,a k⟩⟩

theorem mismatch (f : Nat → Bool) (p : Nat) (h : f (p+p)= !f 0) :
    ∃k,k<p ∧ (f (k+1) ^^ f k)≠(f (k+p+1) ^^ f (k+p)) := by
  apply Classical.byContradiction
  intro no
  have stable (k : Nat) (l : k≤p) : (f k ^^ f (k+p))=(f 0 ^^ f p) := by
    induction k with
    | zero => rw [Nat.zero_add]
    | succ k ih =>
      have same : (f (k+1) ^^ f k)=(f (k+p+1) ^^ f (k+p)) :=
        Classical.byContradiction (fun g=>no ⟨k,l,g⟩)
      rw [←ih (by omega),show k+1+p=k+p+1 by omega]
      exact (by decide : ∀a b c d : Bool,(a ^^ b)=(c ^^ d) → (a ^^ c)=(b ^^ d))
        _ _ _ _ same
  have e := stable p (Nat.le_refl p)
  rw [h] at e
  exact (by decide : ∀a b : Bool,(b ^^ !a)≠(a ^^ b)) _ _ e

private theorem applied : ∀r : Route,∀x y a b : Bool,
    Cascade.word x y=apply r (Cascade.word a b) → (x ^^ a)=r.val.testBit 0 := by
  decide +kernel

theorem effect (x : Row) (j : Int) (t : Nat) :
    (frame x t j ^^ x j)=(Cascade.program x (j+1) t).val.testBit 0 := by
  have p := Cascade.physical x (j+1) t
  unfold Cascade.held at p
  rw [show j+1-1=j by omega] at p
  exact applied _ _ _ _ _ p

def pulse (x : Row) (j : Int) := Cascade.program x (j+1) 12288

theorem active (d : Bool) (i k : Nat) :
    ∃m,k≤m ∧ m<k+2^i ∧
      let x := visitAt d m
      let y := visitAt d (m+2^i)
      let j := tap d (i+1)
      Rightmost y x (tap d i) ∧
      (pulse x j).val.testBit 0≠(pulse y j).val.testBit 0 := by
  let f := fun t=> bank d (k+t) (i+1)
  have c : f (2^i+2^i)= !f 0 := by
    rw [show 2^i+2^i=2^(i+1) by rw [Nat.pow_succ,Nat.mul_two]]
    exact digital d _ _
  obtain ⟨s,l,h⟩ := mismatch f _ c
  refine ⟨k+s,by omega,by omega,?_,?_⟩
  · dsimp only [visitAt]
    rw [Nat.mul_add 12288 (k+s)]
    exact (digit d i).shift _
  dsimp only [pulse]
  rw [←effect,←effect]
  have next (t : Nat) : frame (visitAt d t) 12288=visitAt d (t+1) := by
    rw [visitAt,visitAt,←Ruler.add,Nat.mul_succ]
  rw [next,next]
  unfold f bank at h
  simp only [Nat.add_assoc] at h ⊢
  exact h

/-- At adjacent digits, an actual one-site substitution in the first
row of a visit suffices to change the very next visit of the target.
No other wire or time inside the orbit is changed. -/
theorem adjacent (d : Bool) (i k : Nat) (link : tap d (i+1)+1=tap d i) :
    ∃m,k≤m ∧ m<k+2^i ∧
      let p := tap d i
      let j := tap d (i+1)
      let x := visitAt d m
      let y := change x p true
      x p≠y p ∧ (∀r,r≠p → y r=x r) ∧
        frame y 12288 j≠visitAt d (m+1) j := by
  obtain ⟨m,l,u,e,h⟩ := active d i k
  let x := visitAt d m
  let z := visitAt d (m+2^i)
  let p := tap d i
  let j := tap d (i+1)
  let y := change x p true
  have raw : y p= !x p := by simp [y,change,HiddenTile.Relay.put]
  have other (r) (a : r≠p) : y r=x r := by simp [y,change,HiddenTile.Relay.put,a]
  have equal : pulse y j=pulse z j := by
    apply Cascade.finite
    intro r a _
    rw [show j+1=p from link] at a
    rcases show p=r ∨ p<r by omega with g|g
    · rw [←g,raw]
      exact (by decide : ∀a b : Bool,a≠b → (!b)=a) _ _ e.1
    rw [other _ (by omega)]
    exact (e.2 _ g).symm
  refine ⟨m,l,u,?_,other,?_⟩
  · change x p≠y p
    rw [raw]
    cases x p <;> decide
  change frame y 12288 j≠visitAt d (m+1) j
  rw [show visitAt d (m+1)=frame x 12288 by
    unfold x visitAt;rw [Nat.mul_succ,Ruler.add]]
  intro g
  apply h
  change (pulse x j).val.testBit 0=(pulse z j).val.testBit 0
  rw [←equal,pulse,pulse,←effect,←effect,g,other j (by exact Int.ne_of_lt (grows d i))]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field
