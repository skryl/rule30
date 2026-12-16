import Rule30.QueueDialTriEdit

/-!
Cross-checking the three physical inputs without changing clocks.
Hold the installed Row, E, P, table and tap addresses fixed. Each
of the eight generated tapes has genuine later launches on this
very clock. Here we check all intermediate commands as well.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tri
open Vote (Bits)
open Compass.Pulse (Word)
open Flare.Focus.Path (live)

def elapsed (v : Bits) (k : Nat) := Binary.elapsed machine (tape v) k
def age (v : Bits) (k : Nat) := Binary.age k (state v k).tape
def slot (v w : Bits) (k : Nat) := age w k-Binary.age 0 (tape v)

variable (v w : Bits)

theorem own (k : Nat) : slot v v k=elapsed v k := rfl

private theorem size :
    (clock v).E≤879 ∧ 1252≤age v 2 ∧ (clock v).E.log2=9 := by
  have e : 512≤(clock v).E ∧ (clock v).E≤879 ∧ 1252≤age v 2 := by
    change 512≤Binary.age 0 (tape v) ∧ Binary.age 0 (tape v)≤879 ∧ 1252≤age v 2
    rcases v with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide +kernel
  have h : (clock v).E≠0 := by omega
  have k := (Nat.le_log2 h).mpr (by omega : 2^9≤(clock v).E)
  have l := (Nat.log2_lt h).mpr (by omega : (clock v).E<2^10)
  exact ⟨e.2.1,e.2.2,by omega⟩

theorem aligned (k : Nat) (a : 2≤k) (b : k≤9) :
    (clock v).E+slot v w k=age w k := by
  change (clock v).E+(age w k-(clock v).E)=_
  apply Nat.add_sub_of_le
  have l : live machine (tape w) k := fun i g => here w i (by omega)
  have e : (clock w).E+elapsed w k=age w k := (Binary.reaches rfl l).2.1
  have z : elapsed w 2≤elapsed w k := by
    rcases Nat.eq_or_lt_of_le a with h|h
    · rw [h];exact Nat.le_refl _
    exact Nat.le_of_lt (Binary.earlier (loaded w) rfl l h)
  have f : (clock w).E+elapsed w 2=age w 2 :=
    (Binary.reaches rfl (show live machine (tape w) 2 from fun i h => here w i (by omega))).2.1
  have u := (size v).1
  have y := (size w).2.1
  omega

private theorem fits (k : Nat) (b : k≤9) :
    (state w k).tape.length≤Binary.capacity (clock v) 13 k := by
  have l : live machine (tape w) k := fun i g => here w i (by omega)
  have h : (state w k).tape.length≤Binary.capacity (clock w) 13 k :=
    (Binary.reaches rfl l).2.2
  rw [Binary.capacity,(size w).2.2] at h
  rw [Binary.capacity,(size v).2.2]
  exact h

theorem parses (k : Nat) (a : 2≤k) (b : k≤9) :
    let c := clock v
    let n := slot v w k
    Binary.State c (state w k) n ∧ Binary.parse c 13 (c.row n) k (state w k).tape=true := by
  have l : live machine (tape w) k := fun i g => here w i (by omega)
  have f : (state w k).phase=Queue.phase machine (3*k) :=
    (Binary.reaches (c:=clock w) rfl l).1
  have e := aligned v w k a b
  have u := fits v w k b
  exact ⟨⟨k,f,e,u⟩,(Binary.parsed _ e u ..).mpr ⟨rfl,rfl⟩⟩

theorem next (k : Nat) (a : 2≤k) (b : k≤8) :
    let c := clock v
    let n := slot v w k
    ∃ t,0<t ∧ (∀z,Binary.Move c shape (c.row n) z ↔ z=t) ∧
      n+t=slot v w (k+1) := by
  have l : live machine (tape w) (k+1) := fun i g => here w i (by omega)
  obtain ⟨_,_,t,p,q,h,_⟩ := advance w k l
  have m : ∀z,Binary.Move (clock w) shape ((clock w).row (slot w w k)) z ↔ z=t := q
  have u : slot w w k+t=slot w w (k+1) := h
  have x := aligned v w k a (by omega)
  have y := aligned w w k a (by omega)
  have r := aligned v w (k+1) (by omega) (by omega)
  have s := aligned w w (k+1) (by omega) (by omega)
  refine ⟨t,p,?_,by omega⟩
  have f := fits v w k (by omega)
  have g := fits w w k (by omega)
  have e : (state w k).tape≠[] := l k (by omega)
  unfold age at x y
  cases z : (state w k).tape with
  | nil => exact False.elim (e z)
  | cons head rest =>
    rw [z] at x y f g
    intro i
    have a₁ := Binary.rawMove _ (loaded v) x f i
    have a₂ := Binary.rawMove _ (loaded w) y g i
    exact a₁.trans (a₂.symm.trans (m i))

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tri
