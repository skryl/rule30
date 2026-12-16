import Rule30.WatchHeadCanalSoloLimitFourDistance

/-! A sharp code-distance bound in the eleven sites immediately east
of the initial 35-cell aperture. No plate or other hypothesis outside
the displayed observations is required by separated. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.LimitFour
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)

theorem neighbor : ∀p q : Fin 32,rank p.val=2 → candidate q.val=true →
    ∀k : Fin 5,(∀i : Fin 5,i.val≠k.val → p.val.testBit i.val=q.val.testBit i.val) →
    (p.val=14 ∨ p.val=30) ∧ q.val=p.val+1 := by decide +kernel

variable {x y : Row} {j : Int}

theorem separated (h : Three x j) (g : early y j) (k : Int) :
    ∃i,j+35≤i ∧ i<j+46 ∧ i≠k ∧ x i ≠ y i := by
  apply Classical.byContradiction
  intro e
  have same (i : Int) (a : j+35≤i) (b : i<j+46) (c : i≠k) : x i=y i :=
    Classical.byContradiction (fun d => e ⟨i,a,b,c,d⟩)
  let t : Fin 5 := ⟨(k-j-35).toNat%5,by omega⟩
  have bits : ∀i : Fin 5,i.val≠t.val →
      (label x j).testBit i.val=(label y j).testBit i.val := by
    intro i hi
    simp [label,Plan.Packed.pack_bit,i.isLt]
    apply same <;> unfold t at hi <;> simp only at hi <;> omega
  obtain ⟨p,q⟩ : (label x j=14 ∨ label x j=30) ∧ label y j=label x j+1 :=
    neighbor ⟨_,low x j⟩ ⟨_,low y j⟩ h.ranks.1 (earlyMiddle g).1 t bits
  by_cases c : j+40≤k
  · have z : label x j=label y j := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases u : i<5
      · simp [label,Plan.Packed.pack_bit,u];apply same <;> omega
      simp [label,Plan.Packed.pack_bit,u]
    omega
  apply distinguish h g p q
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases u : i<6
  · simp [extra,Plan.Packed.pack_bit,u];apply same <;> omega
  simp [extra,Plan.Packed.pack_bit,u]

theorem achieved {d : Bool}
    (h : Prefix x j 69 (patch false false false d))
    (g : Prefix y j 69 (patch false true false d)) :
    Three x j ∧ early y j ∧
      ∀i : Nat,i<69 → (x (j+↑i)≠y (j+↑i) ↔ i=35 ∨ i=37) := by
  refine ⟨(sharp h).1,⟨(opening g).packet,(second g).packet⟩,?_⟩
  intro i l
  rw [←h.packet i l,←g.packet i l]
  exact (show ∀d,∀i : Fin 69,
    (patch false false false d).testBit i.val≠(patch false true false d).testBit i.val ↔
      i.val=35 ∨ i.val=37 by decide +kernel) d ⟨i,l⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.LimitFour
