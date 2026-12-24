import Rule30.CouplerStripeSelectBankTogether
import Rule30.CouplerStripeQuartetSignalResult

/-! Each loaded bit can reverse the first selected write.
The same orbit then has the dynamic two-record operation at
unboundedly many disjoint sites. Both the lower word and the
incoming answer affect later operations at every higher rank. -/
namespace Rule30.WriteChain.Select.Bank
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Gate (Op)
open Strip.Head.Train.Compare.Order.Bridge.Bank (tap dest fromTime deeper)
open Quartet (installedEngine newEngine spaced)
open Rule30.WriteChain.Bank

theorem distinguish (xs : List Op) (n : Nat) (b : Bool) (i : Nat) (l : i<n) :
    ∃w z : Nat → Bool, Degree.sameExcept n i w z ∧ w i≠z i ∧
      let x := seed xs n w b
      let y := seed xs n z b
      let s := date xs n
      let j : Int := tap n
      memory x j (s+1)=memory y j (s+1) ∧
      ray x (s+3) (j+3)≠ray y (s+3) (j+3) ∧
      ray x (s+3) (j+4)≠ray y (s+3) (j+4) ∧
      ray x (s+4) (j+5)≠ray y (s+4) (j+5) := by
  obtain ⟨w,z,f,g,d⟩ := Degree.each _ _ (Degree.odd n) _ l
  have r : choice xs n w b≠choice xs n z b := by
    intro h
    unfold choice at h
    exact d (Bool.xor_right_inj.mp h)
  obtain ⟨a,c,e⟩ := addressAt xs n w b
  obtain ⟨h,k,p⟩ := addressAt xs n z b
  refine ⟨w,z,f,g,(branch xs n w b).2.1.trans (branch xs n z b).2.1.symm,?_⟩
  dsimp only
  rw [c,k,a.1,h.1,e,p]
  exact ⟨r,r,fun u => r (Bool.not_inj u)⟩

theorem receiver (xs : List Op) (n : Nat) (w : Nat → Bool) (b : Bool) :
    Dynamic (seed xs n w b) (tap n) (interval n) (date xs n+8*(2*interval n+20)) :=
  active (installedEngine (loaded _ _ _ _))

theorem ongoing (xs : List Op) (n : Nat) (w : Nat → Bool) (b : Bool) (m : Nat) :
    let x := seed xs n w b
    let s := date xs n
    let u := fromTime x s m+interval m+1
    let i := dest x s m
    i+10≤dest x s (m+1) ∧
    Dynamic x i (interval m) (u+8*(2*interval m+20)) ∧
    ∀t,u≤t → ∃v,t<v ∧ v≤t+interval m+1 ∧
      Visit x i v (address x i v) true ∧ Command (ray x (v+2)) (↑i+4) (address x i v) := by
  have h := loaded xs n w b
  have a := newEngine h m
  refine ⟨spaced h m,active a,?_⟩
  intro t l
  obtain ⟨v,r,p,d⟩ := found a.source l (by unfold Strip.Head.Train.Compare.Order.Bridge.Bank.span;omega)
  have z := attempt a.source (t:=v) (Nat.le_trans l (Nat.le_of_lt r)) _ true ⟨rfl,d⟩
  exact ⟨v,r,p,z,(issue z).1⟩

theorem later (xs : List Op) (n : Nat) (w z : Nat → Bool) (b c : Bool)
    (e : Gate.follow xs b≠Gate.follow xs c ∨ ∃i,i<n ∧ w i≠z i)
    (m : Nat) (l : n≤m) :
    Quartet.Signal.Separates (seed xs n w b) (seed xs n z c) (date xs n) (date xs n) m := by
  apply Quartet.Signal.every (loaded xs n w b) (loaded xs n z c) l
  intro a
  rcases e with d|⟨i,r,u⟩
  · exact d a.1
  exact u (a.2 _ r)

end Rule30.WriteChain.Select.Bank
