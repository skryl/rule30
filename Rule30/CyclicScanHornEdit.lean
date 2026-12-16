import Rule30.CyclicScanHornOccupied

/-! A single late cell can exchange survival for the late alarm, or the early alarm for the late one. The entire future control supply survives. The sensor trace agrees with the chosen ordinary branch on every tick, even before the edit. -/
namespace Rule30.CyclicScan.Horn
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
set_option Elab.async false

def pin (u : Bool) : Int := if u then 5 else 7
def edit (x : Row) (u : Bool) : Row := fun i => if i=pin u then !u else x i
def patch (x : Row) (j : Nat) (u : Bool) := edit (visit x j) u
def changed (x : Row) (j : Nat) (u : Bool) (t : Nat) :=
  if t<tick j then run x t else run (patch x j u) (t-tick j)

variable {x y : Row} {p q j : Nat} {u : Bool}

theorem single (g : Ready x p q u u) (l : 2≤j) (h : j<early p q) :
    visit x j (pin u)=u ∧ patch x j u (pin u)=(!u) ∧
    (∀i,i≠pin u → patch x j u i=visit x j i) ∧
    Aligned (patch x j u) (feed p q) (4*j) 0 := by
  have a := g.here j
  rw [stored l h] at a
  obtain ⟨k,s⟩ := g.retains l h
  refine ⟨by cases u;exact s;exact k,by rw [patch,edit,if_pos rfl],
    fun i t => by rw [patch,edit,if_neg t],?_,?_⟩
  · intro i r
    have v : 0≤pin u := by cases u <;> decide
    rw [patch,edit,if_neg (by omega)]
    exact a.base i r
  intro i hi
  change i<8 at hi
  have e : ∀b : Bool,∀t : Fin 8,
      (data 0).testBit t.val=if (0:Int)+↑t.val=pin b then !b else (data (register b b)).testBit t.val :=
    by decide +kernel
  have w : 8≤width (register u u) := by cases u <;> decide
  rw [patch,edit,e u ⟨i,hi⟩]
  rw [a.word i (by omega)]
  rfl

theorem ordinary (g : Ready y p q false true) (l : 2≤j) (h : j<early p q) :
    Aligned (visit y j) (feed p q) (4*j) 0 := by
  have d := g.here j
  rw [stored l h] at d
  exact d

theorem wave (g : Ready x p q u u) (v : Ready y p q false true)
    (l : 2≤j) (h : j<early p q) (t : Nat) :
    changed x j u t sensor=run y t sensor := by
  by_cases z : t<tick j
  · rw [changed,if_pos z]
    apply g.identical v t
    intro i e
    have a := order p q u
    have b := order p q true
    rw [ended,ended]
    have w : i<early p q := by unfold tick at z e;omega
    exact iff_of_false (by omega) (by omega)
  rw [changed,if_neg z,Seven.commonTrace (single g l h).2.2.2 (ordinary v l h),
    visit,←run_add,Nat.add_sub_of_le (Nat.le_of_not_lt z)]

end Rule30.CyclicScan.Horn
