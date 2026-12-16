import Rule30.PentaTollWait

/-! The actual first tested wire can be arbitrarily late.
Intervening there exchanges the complete detector histories of
two rows that initially differed only at site 7. -/
namespace Rule30.Penta.Toll
open Rule30.Penta.Splice.Chime (Source)
open Rule30.HiddenTile.Holly.Home (period)
open Source (board)
set_option Elab.async false
variable {u : Source} {d b : Bool} {n i : Nat}

theorem film.stays (x : Row) (i : Nat) : film x i (run x (cutAt i) (-64))=run x := by
  have e : write (run x (cutAt i)) (run x (cutAt i) (-64))=run x (cutAt i) := by
    funext j;rw [write];split
    · rename_i a;rw [a]
    rfl
  funext t
  rw [film,e]
  split
  · rfl
  rw [←run_add,Nat.add_sub_of_le (by omega)]

theorem Fork.exchange (h : u.Clear d i) (a : u.Clear b i) (t : Nat) :
    let c := run (board u b) (cutAt i) (-64)
    plate.fires (movie u d i c t) ↔ plate.fires (run (board u b) t) := by
  intro c
  have g := (reports h c t).1.trans (reports a c t).1.symm
  unfold movie c at g
  rwa [film.stays] at g

namespace Wait

theorem offered (n : Nat) (d : Bool) :
    run (patch n d) (cutAt (2*n)) (-64)=d := by
  rw [patch,cutAt,(Source.read (running n d)).2.2.2.1,state,below (by omega),if_pos (by omega)]
  rfl

theorem switched (n : Nat) (d : Bool) (t : Nat) :
    let x := patch n d
    let m := film x (2*n) (!(run x (cutAt (2*n)) (-64)))
    (plate.fires (run x t) ↔ ∃k,t=anchor k ∧ 2*n≤k ∧ d=true) ∧
    (plate.fires (m t) ↔ ∃k,t=anchor k ∧ 2*n≤k ∧ d=false) := by
  have q := Fork.exchange (running n d) (running n (!d)) t
  change (plate.fires (film (patch n d) (2*n) (run (patch n (!d)) (cutAt (2*n)) (-64)) t) ↔
    plate.fires (run (patch n (!d)) t)) at q
  rw [offered,reports] at q
  dsimp only
  rw [offered,q]
  refine ⟨reports ..,?_⟩
  cases d <;> simp

theorem late (n : Nat) :
    let x := patch n false
    let y := patch n true
    (∀j : Int,j≠7 → x j=y j) ∧ x 7=false ∧ y 7=true ∧
    (∀t,¬plate.fires (run x t)) ∧
    (∀t,t<anchor (2*n) → ¬plate.fires (run y t)) ∧
    (∀k,2*n≤k → plate.fires (run y (anchor k))) ∧
    (∀t,plate.fires (film x (2*n) true t) ↔ plate.fires (run y t)) ∧
    (∀t,¬plate.fires (film y (2*n) false t)) := by
  refine ⟨fun j l => ?_,rfl,rfl,fun t => ?_,fun t h => ?_,fun k l => ?_,fun t => ?_,fun t => ?_⟩
  · rw [patch,patch,Source.pin _ true,if_neg l]
  · simp only [reports,Bool.false_eq_true,and_false,exists_false,not_false_eq_true]
  · rw [reports]
    rintro ⟨k,rfl,e,_⟩
    unfold anchor period at h
    omega
  · exact (reports ..).mpr ⟨k,rfl,l,rfl⟩
  · rw [reports]
    have q := (switched n false t).2
    rw [offered] at q
    simpa using q
  have q := (switched n true t).2
  rw [offered] at q
  intro g
  obtain ⟨_,_,_,z⟩ := q.mp g
  contradiction

end Wait
end Rule30.Penta.Toll
