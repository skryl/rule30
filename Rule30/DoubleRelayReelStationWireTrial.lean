import Rule30.DoubleRelayReelStationWireLamp

/-!
One edit on the generated contact, compared with one edit on the
earlier B. Both fixed alarms agree on the entire two histories,
including starts before the first intervention.
-/
namespace Rule30.DoubleRelay.Reel.Station.Wire
open HiddenTile.Holly.Home
open Nand (touched)
open Feed (Digit Stream)
set_option Elab.async false

def atContact (x : Row) (e : Nat) := trial x (touched (run x e)) (e+12)
def atInput (x : Row) (e : Nat) := trial x (Digit.b.edit (run x e)) e

variable {x y : Row} {b c : Bool} {p : Nand.Pair} {f : Stream} {i e t : Nat}

theorem atTrial (x y : Row) (e t : Nat) : observed (trial x y e) (e+t) ↔ watch y t := by
  simp only [observed,trial,watch,Nat.add_assoc,Nat.not_lt_of_ge (Nat.le_add_right _ _),
    if_false,Nat.add_sub_cancel_left]

theorem past (g : Live (run x e) f i p c) (q : Nat → Row)
    (a : ∀s,s<e+668 → q s sensor=run x s sensor) (l : t<e+12) :
    observed q t ↔ watch x t := by
  by_cases z : t+4096≤e+668
  · constructor
    · intro h u hu
      rw [←a _ (by omega),h _ hu]
    · intro h u hu
      rw [a _ (by omega),h _ hu]
  let v := e+658-t
  obtain ⟨u,d⟩ := Nine.high v
  have r : v+u.val<4096 := by unfold v;omega
  have o : t+(v+u.val)=e+(658+u.val) := by unfold v;omega
  have j : run x (t+(v+u.val)) sensor=false := by rw [o,run_add,g.ready.blank]
  constructor
  · intro h
    rw [←h _ r,a _ (by omega),j] at d
    contradiction
  · intro h
    rw [←h _ r,j] at d
    contradiction

theorem firstSamples (x : Row) (e s : Nat) (l : s<e+668) :
    atContact x e s sensor=run x s sensor := by
  rw [atContact,trial]
  split
  · rfl
  · have a : ∀j,j<0 → touched (run x e) j=run x (e+12) j := by
      intro j z
      rw [run_add]
      exact if_neg (by omega)
    rw [linked a _ (by omega),show e+12+(s-(e+12))=s by omega]

theorem inputSamples (x : Row) (e s : Nat) (l : s<e+668) :
    atInput x e s sensor=run x s sensor := by
  rw [atInput,trial]
  split
  · rfl
  · have a : ∀j,j<0 → Digit.b.edit (run x e) j=run x e j := by
      intro j z
      exact if_neg (show j≠(7:Int) by omega)
    rw [linked a _ (by omega),show e+(s-e)=s by omega]

theorem sameColumn (g : Live (run x e) f i (true,b) true) (t : Nat) :
    observed (atContact x e) t ↔ observed (atInput x e) t := by
  by_cases z : t<e+12
  · exact (past g _ (firstSamples x e) z).trans (past g _ (inputSamples x e) z).symm
  let u := t-(e+12)
  have a : t=e+12+u := by unfold u;omega
  have d : t=e+(12+u) := by unfold u;omega
  exact (a.symm ▸ atTrial x (touched (run x e)) (e+12) u :
      observed (atContact x e) t ↔ watch (touched (run x e)) u).trans
    ((heard g u).trans (d.symm ▸ (atTrial x (Digit.b.edit (run x e)) e (12+u)).symm))

private theorem before (g : Live x f i p c) (lt : t<12) : ¬lamp.fires (run x t) := by
  intro h
  obtain ⟨k,z,_⟩ := (g.detect t).mp h
  unfold moment at z
  omega

theorem sameLamp (g : Live (run x e) f i (true,b) true) (t : Nat) :
    lamp.fires (atContact x e t) ↔ lamp.fires (atInput x e t) := by
  unfold atContact atInput trial
  by_cases z : t<e
  · rw [if_pos (by omega),if_pos z]
  rw [if_neg z]
  split
  · have a : run x t=run (run x e) (t-e) := by rw [←run_add,Nat.add_sub_of_le (by omega)]
    rw [a]
    exact iff_of_false (before g (by omega)) (before (g.edit .b) (by omega))
  · rw [detect g,show 12+(t-(e+12))=t-e by omega]

theorem pastInput (g : Live (run x e) f i p c) (l : t<e) :
    observed (atInput x e) t ↔ watch x t :=
  past g _ (inputSamples x e) (by omega)

theorem futureInput (g : Live (run x e) f i p c) (l : e≤t) :
    observed (atInput x e) t ↔ lamp.fires (atInput x e t) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [atInput,atTrial,trial,if_neg (by omega),Nat.add_sub_cancel_left]
  exact ((g.edit .b).equivalent _).symm

end Rule30.DoubleRelay.Reel.Station.Wire
