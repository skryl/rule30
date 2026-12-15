import Rule30.CyclicScanColumnFirst

/-! Exact first spatial and temporal detections for the generated
verdict and a diagnostic single-site launch. Times for the latter are
relative to the edit. -/
namespace Rule30.CyclicScan
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

namespace Column

theorem crossing {x : Row} {j : Int} {m d t : Nat} {bs : List Piece}
    (p : Hot (frame x d) j (Balance.blanks m++middle::bs))
    (s : j+↑d= -12+10*↑m) (l : d≤t) (r : t<d+68*m+42) : ¬seen x t := by
  rw [coordinate]
  by_cases a : t<d+68*m
  · have v := past p (t:=t-d) (by omega)
    rw [←Ruler.add,Nat.add_sub_of_le l,show j-10*↑m-7-↑(t-d)= -19-↑t by omega] at v
    exact v
  have g := p.travel
  rw [(Balance.plain m).1,(Balance.plain m).2.1,←Ruler.add] at g
  have v := last g (t:=t-(d+68*m)) (by omega)
  rw [←Ruler.add,Nat.add_sub_of_le (by omega),
    show j-↑(78*m:Nat)-7-↑(t-(d+68*m))= -19-↑t by omega] at v
  exact v

def firstAt (x : Row) (t : Nat) := seen x t ∧ ∀ u<t, ¬seen x u

theorem ordered {w : Input} (h : high w=0) :
    firstAt (board w) (report w.length+42) := by
  refine ⟨pulse h,?_⟩
  intro t l a
  have p : seen (raw w) t := by
    rw [coordinate]
    intro k
    have z := k.isLt
    rw [←Ruler.add,←upper _ _ _ (by unfold port deadline report at *;omega),
      frame,show -19-↑t+6-↑k.val+↑(t+k.val)=(-13:Int) by omega]
    exact a k
  have f := installed w
  rw [pieces,runway,List.append_assoc] at f
  have b := bankSize w
  by_cases d : t<68+ticks (tracks w)
  · obtain ⟨j,q,r,c,g,u,_⟩ := f.slice t d
    apply exclude c (-19-↑t) _ _ ((coordinate _ _).mp p)
    · rw [width_append,width_append,(Balance.plain _).1]
      unfold launch report at *;omega
    unfold launch at *;omega
  exact crossing f.travel (by unfold launch;omega) (by omega)
    (by unfold report at *;omega) p

theorem firstDate (v : List Bool) (t : Nat) :
    firstAt (Rule30.CyclicScan.code.row v) t ↔
    CyclicBank.Stops (CyclicBank.beginTape v) ∧ t=report (encode v).length+42 := by
  rw [encoded,stops]
  constructor
  · rintro ⟨p,q⟩
    have z : high (encode v)=0 := Nat.eq_zero_of_not_pos fun r => silent r _ p
    have a := ordered z
    exact ⟨z,Nat.le_antisymm (Nat.le_of_not_gt fun l => q _ l a.1)
      (Nat.le_of_not_gt fun l => a.2 _ l p)⟩
  rintro ⟨h,rfl⟩
  exact ordered h

end Column

theorem Start.earliest {x : Row} (h : Start x) : Column.firstAt x 1062 := by
  refine ⟨h.seen,?_⟩
  intro t l
  by_cases k : t<68
  · rw [Column.coordinate]
    have c := (h.approach t (by omega)).1
    exact Column.exclude c _ (by rw [width_append,(Balance.plain _).1];omega) (by omega)
  exact Column.crossing h.wake (by decide) (by omega) l

theorem oneBit (v : List Bool) (h : ¬CyclicBank.Stops (CyclicBank.beginTape v)) :
    let t := contact (encode v).length
    let x := run (code.row v) t
    let y := CyclicBank.edit x 149
    x 149=false ∧ (∀ u, ¬Balance.detector.fires (run (code.row v) u)) ∧
    (∀ u, ¬Column.seen (code.row v) u) ∧
    Balance.firstAt y 1020 ∧ Column.firstAt y 1062 := by
  have a : 0<high (encode v) := Nat.pos_of_ne_zero fun e => h ((stops v).mpr e)
  rw [encoded]
  obtain ⟨b,c⟩ := (idle a).trigger
  exact ⟨b,quiet a,Column.silent a,Start.first c,Start.earliest c⟩

end Rule30.CyclicScan
