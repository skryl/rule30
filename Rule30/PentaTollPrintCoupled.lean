import Rule30.PentaTollPrintSource
import Rule30.PentaTollPrintCausal

/-! A single raw input flip and a single generated head flip
are distinguishable on the data stream yet affect exactly the
same detector starts. No verdict is used for preparation. -/
namespace Rule30.Penta.Toll.Chart.Two
open Rule30.Penta.Slant
open Slant.Difference (sourceWord diff)
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
variable {s : Difference.Data} {i : Nat}

theorem swaps (p : Pair) (j : Bool) : diff (changed p j)=(!diff p) := by
  rcases p with ⟨_|_,_|_⟩ <;> cases j <;> rfl

theorem altered (h : i<s.length) (j : Bool) :
    let x := install (sourceWord s)
    let m := Binary.edge x i j.toNat
    let c := !(query x i)
    let n := Wire.movie x i c
    (List.range 62).map (fun k => m (period*i+time k) (pos k))=written masks (changed s[i] j) ∧
    (List.range 62).map (fun k => n (period*i+time k) (pos k))=written masks s[i] ∧
    m (Wire.date i) Wire.site=c ∧ n (Wire.date i) Wire.site=c ∧
    (∀t,plate.fires (m t) ↔ plate.fires (n t)) := by
  dsimp only
  have l : tables s.length i=table := by rw [tables,if_pos h]
  have a : pairs s i=s[i] := by rw [pairs,List.getElem?_eq_getElem h];rfl
  have b := wire (tables s.length) (pairs s) i j
  have g := still (tables s.length) (pairs s) i j
  rw [l,a] at b g
  simp only [issued]
  rw [encoded,raw]
  refine ⟨g,?_,?_,?_,?_⟩
  · rw [unchanged,l,a];rfl
  · rw [b,fired,a]
    exact swaps _ _
  · rw [Wire.edited,Wire.write,if_pos rfl]
  intro t
  rw [(impact _ _ _ _ _).1,(edit _ _ _ _ _).1]
  refine exists_congr (fun k => and_congr_right (fun _ => ?_))
  by_cases e : k=i
  · rw [e,if_pos rfl,if_pos rfl,l,fired]
    exact congrArg (fun b => b=true) (swaps _ _) |>.to_iff
  rw [if_neg e,if_neg e]

theorem linked (s : Difference.Data) :
    let w := sourceWord s
    let x := install w
    let n := s.length
    commands x n=w ∧
    firstWrite x n=tape w w.length ∧
    secondWrite x n=tape w (w.length+(tape w w.length).length) ∧
    (∀i,i<n → ∃r,tape w (w.length+18*i+9)=query x i :: r) ∧
    (∀t,plate.fires (run x t) ↔ ∃i,t=anchor i ∧ query x i=true) ∧
    (∀t,sparse (run x) t ↔ plate.fires (run x t)) ∧
    (Slant.drains w ↔ plate.eventually x) :=
  ⟨(sweeps s).1,(sweeps s).2.1,(sweeps s).2.2.1,fun _ h => (head h).2.2.2,
    rings s,(Two.exact s).2,(Two.exact s).1⟩

end Rule30.Penta.Toll.Chart.Two
