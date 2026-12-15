import Rule30.HiddenTileYewSlot

/-! Finite two-card demonstration. A single initial bit and
either of two later single-site interventions alter both the
arrival time and the index read at the next card. -/
namespace Rule30.HiddenTile.Yew.Short
open Difference.Pivot.Port (Card paint)
open Oak (Strike)

def code (n : Nat) (a c : Card) : Encoding where
  left := ⟨[false],by decide⟩
  right := ⟨[false],by decide⟩
  start _ := -↑(width n 13)
  data w := List.ofFn fun i : Fin (width n 13+2) =>
    let j := -↑(width n 13)+↑i.val
    if j<0 then panel a (fixed n (paint 0 c blank)) j
    else if j=0 then w.head?.getD false else true

def board (n : Nat) (a c : Card) (s : Bool) := (code n a c).row [s]

def Response (z : Row) (n : Nat) (c : Card) (b : Bool) :=
  (∀t,Listen z n t ↔ t=delay n b) ∧
  Strip (dock z n b) (-14) 14 c.bits ∧
  dock z n b 0=(!b) ∧ run (dock z n b) 7 (-7)=c.use (!b)

variable {x : Row} {a c : Card} {n d k : Nat} {s b : Bool}

theorem installation (n : Nat) (a c : Card) (s : Bool) :
    Loaded (board n a c s) s a n 13 (paint 0 c blank) := by
  have f (i : Int) (l : -↑(width n 13)≤i) (h : i≤0) :
      board n a c s i=if i<0 then panel a (fixed n (paint 0 c blank)) i else s := by
    rw [board,Encoding.row]
    simp only [code,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,List.head?_cons,
      Option.getD_some]
    split
    · omega
    split
    · rw [show -↑(width n 13)+↑(i- -↑(width n 13)).toNat=i by omega]
      split
      · rfl
      rw [if_pos (by omega)]
    omega
  exact ⟨(f 0 (by omega) (by omega)).trans (if_neg (by omega)),
    fun i l h => (f _ l (by omega)).trans (if_pos h)⟩

theorem literal (n : Nat) (a c : Card) :
    Mast.flip (board n a c false) 0=board n a c true := by
  funext i
  by_cases e : i=0
  · rw [e,Mast.flip,if_pos rfl,(installation ..).1,(installation ..).1]
    rfl
  rw [Mast.flip,if_neg e,board,board,Encoding.row,Encoding.row]
  simp only [code,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rfl
  split
  · rw [show -↑(width n 13)+↑(i- -↑(width n 13)).toNat=i by omega]
    simp only [if_neg e]
  rfl

theorem reports (g : Armed x b n 13 (paint 0 c blank)) (l : 128∣n+3) :
    Response x n c b := ⟨fun _ => g.clasp.listens,packet g l,g.arrive.1,choice g l⟩

theorem outcome (l : 128∣n+3) (a c : Card) (s : Bool) :
    let x := board n a c s
    (Cedar.occupied (Oak.window x) ↔ a.use s=true) ∧
    Response (outlet x) n c (a.use s) := by
  have g := installation n a c s
  exact ⟨g.fires,reports g.sends l⟩

theorem veto (l : 128∣n+3) (a c : Card) (s : Bool)
    (p : a.use s=true) (e : Strike d k) :
    Response (cancel (board n a c s) d k) n c false :=
  reports ((installation n a c s).canceled p e) l

theorem exampleDates : width 125 13+2=75889 ∧
    ticks 125 true=60242 ∧ stepBy 125 true-1= -15632 ∧
    ticks 125 false=73170 ∧ stepBy 125 false-1= -2704 := by decide +kernel

end Rule30.HiddenTile.Yew.Short
