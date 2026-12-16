import Rule30.PentaTollPrintRead

/-! The live wire equals a generated cyclic tag head after the
initial sweep. Every such head is tested, even after earlier
positive answers. Toggling any one changes just its own answer. -/
namespace Rule30.Penta.Toll.Chart.Two
open Rule30.Penta.Slant
open Slant.Difference (sourceWord diff)
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
variable {s : Difference.Data} {i : Nat}

def query (x : Row) (i : Nat) := run x (Wire.date i) Wire.site
def fired (s : Difference.Data) (i : Nat) := diff (pairs s i)

theorem flag (s : Difference.Data) (i : Nat) :
    (tables s.length i).flag (pairs s i)=fired s i := by
  rw [tables,fired]
  by_cases l : i<s.length
  · rw [if_pos l];rfl
  rw [if_neg l,pairs,List.getElem?_eq_none (by omega)]
  split <;> rfl

theorem low (s : Difference.Data) (i : Nat) (l : s.length≤i) : fired s i=false := by
  rw [fired,pairs,List.getElem?_eq_none l];rfl

theorem issued (s : Difference.Data) (i : Nat) :
    query (install (sourceWord s)) i=fired s i := by
  rw [encoded,query,raw,←flag]
  exact (physical (tables s.length) (pairs s) i).2.2.2.2.2.1

theorem head (h : i<s.length) :
    let w := sourceWord s
    let x := install w
    run x (period*i) (-1)=s[i].1 ∧ run x (period*i+169) (-79)=s[i].2 ∧
    bit (panel x i)=query x i ∧
    ∃r,tape w (w.length+18*i+9)=query x i :: r := by
  have a := physical (tables s.length) (pairs s) i
  have b : pairs s i=s[i] := by rw [pairs,List.getElem?_eq_getElem h];rfl
  have g := Difference.contact (s.take i) (s.drop (i+1)) s[i]
  rw [List.getElem_cons_drop h,List.take_append_drop,List.length_take,Nat.min_eq_left (by omega)] at g
  dsimp only
  rw [issued,encoded,fired,b,printAt,tables,if_pos h,b]
  exact ⟨a.1.trans (congrArg Prod.fst b),a.2.1.trans (congrArg Prod.snd b),
    (groups s[i]).2.2.2.2.2,g⟩

theorem rings (s : Difference.Data) (t : Nat) :
    let x := install (sourceWord s)
    plate.fires (run x t) ↔ ∃k,t=anchor k ∧ query x k=true := by
  dsimp only
  simp only [issued]
  rw [encoded,raw,reports]
  simp only [flag]

theorem exact (s : Difference.Data) :
    let w := sourceWord s
    let x := install w
    (Slant.drains w ↔ plate.eventually x) ∧
    (∀t,sparse (run x) t ↔ plate.fires (run x t)) := by
  refine ⟨?_,?_⟩
  · dsimp only
    rw [Difference.correct,Difference.changes]
    constructor
    · rintro ⟨p,m,d⟩
      obtain ⟨j,h,rfl⟩ := List.mem_iff_getElem.mp m
      exact ⟨_,(rings s _).mpr ⟨j,rfl,by rw [issued,fired,pairs,List.getElem?_eq_getElem h];exact d⟩⟩
    rintro ⟨t,g⟩
    obtain ⟨k,_,q⟩ := (rings s t).mp g
    rw [issued] at q
    by_cases l : k<s.length
    · rw [fired,pairs,List.getElem?_eq_getElem l] at q
      exact ⟨_,List.getElem_mem l,q⟩
    rw [low _ _ (by omega)] at q
    contradiction
  dsimp only
  rw [encoded]
  exact taps _ _

theorem toggle (s : Difference.Data) (i t : Nat) :
    let x := install (sourceWord s)
    let m := Wire.movie x i (!(query x i))
    (plate.fires (m t) ↔ ∃k,t=anchor k ∧
      (if k=i then !(query x k) else query x k)=true) ∧
    (sparse m t ↔ plate.fires (m t)) := by
  dsimp only
  simp only [issued]
  rw [encoded]
  have q := edit (tables s.length) (pairs s) i (!(fired s i)) t
  refine ⟨q.1.trans ?_,q.2.1⟩
  refine exists_congr (fun k => and_congr_right (fun _ => ?_))
  rw [flag]
  by_cases a : k=i
  · rw [a]
  rw [if_neg a,if_neg a]

end Rule30.Penta.Toll.Chart.Two
