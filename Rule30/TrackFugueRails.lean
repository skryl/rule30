import Rule30.TrackFugueLayout

/-! The X and Y snapshots are sets of distinct contacts in each
1,840-cell block. A word is always read from the same physical
offsets, with no branching on the source tape. -/
namespace Rule30.TrackFugue
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 2600
set_option maxHeartbeats 4500000

theorem separated :
    (tape Xsites).Nodup ∧ (tape Ysites).Nodup ∧
    (tape Xsites).length=64 ∧ (tape Ysites).length=224 ∧
    (tape Xsites).all (fun j => decide (j<1816))=true ∧
    (tape Ysites).all (fun j => decide (j<1816))=true := by
  decide +kernel

theorem close {F : Nat → List Nat} (h : (tape F).all (fun j => decide (j<1816))=true)
    {i j : Nat} (l : i<8) (k : j∈F i) : j<1816 := by
  exact of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr l,k⟩))

theorem bound_X {i j : Nat} (l : i<8) (k : j∈Xsites i) : j<1816 :=
  close separated.2.2.2.2.1 l k

theorem bound_Y {i j : Nat} (l : i<8) (k : j∈Ysites i) : j<1816 :=
  close separated.2.2.2.2.2 l k

theorem placed_strip (u w v : Word) (t : Nat) :
    Has (run (code.row (u++(w++v))) t) (origin u.length t) (230*w.length) (strip w t) := by
  induction w generalizing u with
  | nil => intro i l;simp at l
  | cons a w ih =>
    have l := letter u (w++v) a t
    have r := ih (u++[a])
    rw [List.append_assoc,show origin (u++[a]).length t=origin u.length t+↑(230:Nat) by
      simp only [List.length_append,List.length_singleton,origin];omega] at r
    rw [List.length_cons,show 230*(w.length+1)=230+230*w.length by omega]
    exact l.append r

def row (u v : Word) (a : Bool) := install.row (letters (u++a::v))

theorem carried (u v : Word) (a : Bool) (t : Nat) :
    Has (run (row u v a) t) (base u.length t) 1840 (frame a t) := by
  rw [row,ready,arrange,List.flatMap_append,List.flatMap_cons]
  have l := placed_strip (arrange u) (wired a) (arrange v) t
  rw [span,show origin (↑(8*u.length:Nat)) t=base u.length t by unfold origin base;omega] at l
  exact l

theorem frame_wrap (a : Bool) (t : Nat) : frame a (t%12)=frame a t := by
  have f (w : Word) : strip w (t%12)=strip w t := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      have e : bits b (t%12)=bits b t := wrapped (some b) t
      simp only [strip,List.foldr_cons,e] at ih ⊢
      rw [ih]
  exact f _

def hot (b : Bool) (k : Nat) := if k%2=0 then b else !b
def phase (k : Nat) := if k%2=0 then 0 else 6
def clock (k : Nat) := 954*k

theorem during (u v : Word) (a : Bool) (k j : Nat) :
    Has (run (row u v a) (clock k+j)) (base u.length (clock k+j)) 1840 (frame a (phase k+j)) := by
  rw [←frame_wrap,show (phase k+j)%12=(clock k+j)%12 by unfold phase clock;split <;> omega,frame_wrap]
  exact carried _ _ _ _

def padY (a : Bool) := Y a ++ List.replicate (if a then 0 else 16) false
def blank := List.replicate 8 false
def trim (w : Word) := if w[3]?=some true then w else w.take 12
def keep (w : Word) := if w.contains true then w else []
def clone (p : Nat) (js : List Nat) := js.map p.testBit
def pick (x : Row) (z : Int) (js : List Nat) := js.map fun j : Nat => x (z+j)

theorem checked (a : Bool) (k : Nat) (i : Fin 8) :
    clone (frame a (phase k)) (Xsites i.val)=Weave.letter ((tile (hot a k))[i.val]?.getD false) ∧
    clone (frame a (phase k+145)) (Ysites i.val)=padY ((tile (hot a k))[i.val]?.getD false) := by
  unfold hot phase
  by_cases l : k%2=0 <;> simp only [l,↓reduceIte] <;> cases a <;> decide +revert +kernel

theorem X_read (u v : Word) (a : Bool) (k : Nat) (i : Fin 8) :
    pick (run (row u v a) (clock k)) (base u.length (clock k)) (Xsites i.val)=
      Weave.letter ((tile (hot a k))[i.val]?.getD false) := by
  rw [←(checked a k i).1]
  have h := during u v a k 0
  exact List.map_congr_left fun j l => (h j (Nat.lt_trans (bound_X i.isLt l) (by decide))).symm

theorem Y_read (u v : Word) (a : Bool) (k : Nat) (i : Fin 8) :
    pick (run (row u v a) (clock k+145)) (base u.length (clock k+145)) (Ysites i.val)=
      padY ((tile (hot a k))[i.val]?.getD false) := by
  rw [←(checked a k i).2]
  have h := during u v a k 145
  exact List.map_congr_left fun j l => (h j (Nat.lt_trans (bound_Y i.isLt l) (by decide))).symm

end Rule30.TrackFugue
