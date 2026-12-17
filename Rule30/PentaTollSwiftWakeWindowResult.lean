import Rule30.PentaTollSwiftWakeWindowControl
import Rule30.PentaTollSwiftWakeClosedDigits

/-!
On the three-state stationary counter, the first two digits of the
serial counter are the very same outputs that return as operands.
There is one input-independent path, with no choice of precision
in the initial row. Only the offset of a higher digit within the
raw stream can depend on the row.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Window
open Transit.Front
open Chart (Pair)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def bound (n : Nat) := 69537*2^(6+n)+139074

theorem inputs (s : Pair) :
    let x := Closed.row .three s
    raw x 0 0=run x 69537 4 ∧ raw x 0 1=run x 69537 5 ∧
    run x 69538 5=(!(raw x 0 1 && raw x 0 0)) ∧
    run x 69539 5=(raw x 0 1 ^^ raw x 0 0) := by
  have h := Closed.ready .three s
  have v := Closed.transfer h 0
  exact ⟨v.1.symm,v.2.symm,Closed.consume h 0⟩

theorem counter (s : Pair) :
    let x := Closed.row .three s
    ∃ r, Rays x 1 r ∧ r 6=4 ∧ r 7=3 ∧
      (∀ i,offset r i<offset r (i+1)) ∧
      ∀ n m,bound n≤m →
        (∀ j,j<bound n → date m j≤elapsed (m+1)) ∧
        (∀ d,0<d → d<2^n → ∃ j,j<bound n ∧ raw x (m+d) j≠raw x m j) ∧
        (∀ w : Nat → Bool,∃ k,m≤k ∧ k<m+2^n ∧
          ∀ i,i<n → offset r i<bound n ∧ raw x k (offset r i)=w i) := by
  obtain ⟨r,h,_,p,v⟩ := Closed.register .three s
  have a : r 6=4 := v ⟨6,by decide⟩
  refine ⟨r,h,a,v ⟨7,by decide⟩,fun i => later h a (Nat.lt_succ_self _),?_⟩
  intro n m l
  apply uniform h a n m _ _ l
  have b := (p (6+n)).1
  unfold offset bound
  omega

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Window
