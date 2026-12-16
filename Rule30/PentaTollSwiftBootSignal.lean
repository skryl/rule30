import Rule30.PentaTollSwiftBootTable
import Rule30.PentaTollSwiftBootFlow

/-! Every physical high lamp has a live destination. This and all
initialization facts are independent of the return hypothesis. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot
open Literal (Token)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

variable {w : List Token} {x : Row}

def Initial (w : List Token) := ∀i (l : i<w.length),w[i]∈Literal.options

theorem loadedBit (w : List Token) (x : Row) {j : Nat} (l : j<width w) :
    receive cards (menu w) x j=Nine.fixed.seedBit w j := by
  have d := span w
  change (Nine.fixed.openAt j && wire (menu w) x j)=_
  rw [wire,menu,if_pos (by omega)]
  cases a : Nine.fixed.openAt j with
  | true => exact Nine.fixed.startAt w j a
  | false =>
    rw [Bool.false_and]
    symm
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨i,b,rfl⟩ := (Nine.fixed.seedBit_iff w j).mp h
    rw [Nine.fixed.openRoot] at a
    contradiction

theorem initialLow (e : Fits x cards (menu w)) {k : Nat} (l : k<delay w) : voice x k=false := by
  apply Bool.eq_false_iff.mpr
  intro b
  have u := active e k b
  rw [loadedBit _ _ (by unfold width;omega)] at u
  have z := ((Nine.fixed.seedBit_iff _ _).mp u).bounds
  unfold delay at l
  omega

theorem heard (m : Initial w) (j : Nat) (b : receive cards (menu w) x j=true) :
    Prune.accept j=true := by
  by_cases h : j<width w
  · rw [loadedBit _ _ h] at b
    exact Prune.first m ((Nine.fixed.seedBit_iff _ _).mp b)
  have s := span w
  change (Nine.fixed.openAt j && wire (menu w) x j)=true at b
  rw [wire,menu,if_neg (by omega),echo] at b
  split at b
  · rename_i r
    obtain ⟨i,l,h'⟩ := ((listens _).mp r).2
    have t : Nine.fixed.openAt (3*(j/3)+j%3)=true := by
      rw [Nat.div_add_mod]
      exact ((Bool.and_eq_true _ _).mp b).1
    have v := Nine.Code.unique (u:=j%3) (by omega) l t (Prune.allowed h')
    rwa [←v,Nat.div_add_mod] at h'
  exact False.elim (Bool.false_ne_true ((Bool.and_eq_true _ _).mp b).2)

theorem emitted (e : Fits x cards (menu w)) {k : Nat} (b : voice x k=true) :
    Prune.lamp (Nine.fixed.address (k/3)) (k%3)=true := by
  have v := (e.effect (k/3)).output
  have r : (cards (k/3)).admit (pair x cards (menu w) (k/3))=
      (carry (control cards) (receive cards (menu w) x) (k/3),
        receive cards (menu w) x (k/3)) := rfl
  rw [r,active e k b] at v
  have t : (lights (run x (length*(k/3))))[k%3]?=some true := by
    rw [voice] at b
    have g : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
    rcases g with a|a|a <;> simp only [a,lights,←run_add,offset] at b ⊢ <;> exact congrArg some b
  rw [v] at t
  change Prune.may (cards (k/3)).act (k%3)=true
  rw [Prune.may,Bool.or_eq_true,beq_iff_eq,beq_iff_eq]
  cases q : carry (control cards) (receive cards (menu w) x) (k/3)
  · rw [q] at t;exact .inl t
  rw [q] at t;exact .inr t

theorem destination (m : Initial w) (e : Fits x cards (menu w)) {k : Nat} (b : voice x k=true) :
    delay w≤k ∧ listen k=true := by
  have g := heard m (k/3) (active e _ b)
  have r := Reach.closed Nine.fixed Literal.options Prune.lamp g (by omega) (emitted e b)
  have t := Reach.west Nine.fixed (Prune.allowed g) (i:=k%3) (by omega)
  rw [Nat.div_add_mod,Nine.Code.route,Nat.mul_one,Nat.add_assoc,Nat.add_comm] at r t
  rw [Reach.same] at r
  have v := Nine.fixed.fromEastPeriod (3*k+Nine.fixed.tritAt (k/3)) 1
  rw [Nat.mul_one] at v
  rw [v,Nine.Code.fromEast] at t
  have a := Nine.fixed.tritBound (k/3)
  refine ⟨Nat.le_of_not_gt (fun l => Bool.false_ne_true ((initialLow e l).symm.trans b)),
    (listens k).mpr ⟨?_,_,a,r⟩⟩
  rwa [Nine.Code.fromEast,show (3*k+2)/81=(3*k+Nine.fixed.tritAt (k/3))/81 by omega]

end Rule30.Penta.Toll.Swift.Hold.Boot
