import Rule30.HiddenTileDrumTail
import Rule30.HiddenTileDrumQueue

/-! A finite decision for every installed periodic tail, and
an unconditional positive report for each Fast clock, including
clocks whose right half is not assumed eventually periodic. -/
namespace Rule30.HiddenTile.Drum.Retreat
open Rotor.Front.Pair.Compass.Queue

variable {x : Row} {p r : Nat}

theorem Silent.ray (a : Silent x) (i : Int) {t : Nat} (l : 91*i.natAbs≤t) :
    run x t (i+↑t)=field t (i+↑t) := by
  have b : (↑(i+↑t).toNat:Int)=i+↑t := by omega
  have y := a.fast (r:=25) (j:=(i+↑t).toNat) (t:=t) a.1 (by omega)
  rwa [b] at y

theorem senses {i : Int} (h : Before x (field 0) 25) (v : Reverses x i p) :
    alarm.eventually x := by
  apply Classical.byContradiction
  intro no
  have a : Silent x := ⟨h,no⟩
  obtain ⟨s,_,_,_,_,q⟩ := window p i
  let t := 91*i.natAbs+s
  apply v t
  rw [a.ray _ (by unfold t;omega),a.ray _ (by unfold t;omega)]
  exact (congruent (by unfold t;omega)).trans (q.symm.trans (congruent (by unfold t;omega)))

theorem clock (c : Fast.Clock) (h : Before c.x (field 0) 25) :
    alarm.eventually c.x := senses h (reversal c 0)

theorem finite (h : Before x (field 0) 25) (e : East x r p) (l : 0<p) :
    alarm.eventually x ↔ ∃ i : Fin (r+13*p), x i.val≠field 0 i.val := by
  rw [classifies h e l]
  constructor
  · intro d
    apply Classical.byContradiction
    intro no
    have b := e.multiple 13
    have y : ∀ j : Nat,x j=field 0 j := by
      intro j
      induction j using Nat.strongRecOn with
      | ind j ih =>
        by_cases g : j<r+13*p
        · exact Classical.byContradiction fun v => no ⟨⟨j,g⟩,v⟩
        let k := j-13*p
        have v : k<j := by unfold k;omega
        have w := b k (by unfold k;omega)
        rw [show (↑k:Int)+↑(13*p)=↑j by unfold k;omega,ih _ v] at w
        exact w.trans (congruent (by unfold k;omega))
    apply d
    funext i
    by_cases g : i<25
    · exact h i g
    have z := y i.toNat
    rwa [show (↑i.toNat:Int)=i by omega] at z
  rintro ⟨i,d⟩ v
  exact d (congrFun v _)

def decideAlarm (e : Encoding) (w : List Bool) : Bool :=
  let n := (e.start w).toNat+(e.data w).length+13*e.right.bits.length
  !(decide (∀ i : Fin n, e.row w i.val=field 0 i.val))

theorem decides (e : Encoding) (w : List Bool) (h : Before (e.row w) (field 0) 25) :
    alarm.eventually (e.row w) ↔ decideAlarm e w=true := by
  rw [finite h (installed e w) e.right.positive]
  simp only [decideAlarm,Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · rintro ⟨i,v⟩ b
    exact v (b i)
  intro no
  exact Classical.byContradiction fun c => no fun i => Classical.byContradiction fun v => c ⟨i,v⟩

end Rule30.HiddenTile.Drum.Retreat
