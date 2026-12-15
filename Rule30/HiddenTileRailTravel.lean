import Rule30.HiddenTileRailField

namespace Rule30.HiddenTile.Rail
open Pace Pace.Piece
open Ruler (frame)

variable {x : Row} {j : Int} {t : Nat} {b : Bool}

theorem history {q : Nat} (p : (table middle q).On x j) (l : q+t≤68) :
    (table middle (q+t)).On (frame x t) j := by
  induction t with
  | zero => rw [Ruler.origin,Nat.add_zero];exact p
  | succ t ih =>
    obtain ⟨i,h,v⟩ := ih (by omega)
    have g := List.all_eq_true.mp (Pace.checked middle (q+t)
      (by change q+t<68;omega)) i (List.mem_range.mpr h)
    rw [Book.test,Bool.and_eq_true] at g
    rw [←Nat.add_assoc]
    exact Book.sound g.2 v

theorem regular {q : Nat} (p : (table middle q).On x j) (a : q%17=0) (l : q+t<68) :
    Strip (frame x t) j 2 (Buffer.idlePair t) := by
  obtain ⟨i,h,v⟩ := history p (t:=t) (by omega)
  have g := List.all_eq_true.mp (Pace.checked middle (q+t)
    (by change q+t<68;omega)) i (List.mem_range.mpr h)
  rw [Book.test,Bool.and_eq_true,decide_eq_true_eq] at g
  have z := v.trim g.1.1 g.1.2
  unfold phase clock at z
  rw [show (0+(q+t))%17=t%17 by omega] at z
  exact z

theorem start (h : State x j true) : (table middle 0).On x (j-78) := by
  have q : Hot x j [middle] := ⟨⟨h.1.last,trivial⟩,h.2⟩
  exact q.enter.2

theorem high (h : State x j true) : State (run x 68) (j-10) true := by
  have f := start h
  have g := h.1.cut.hold (t:=68) (fun _ l => regular f (by decide) (by omega))
  exact atEnd g (history f (t:=68) (by decide))

theorem low (h : State x j false) : State (run x 68) (j-10) false := by
  have f : (table middle 51).On x j := h.2
  have g := h.1.hold (t:=17) (fun _ l => regular f (by decide) (by omega))
  have u : State (frame x 17) j true :=
    ⟨g,history f (t:=17) (by decide)⟩
  have v := start u
  have a := u.1.cut.hold (t:=51) (fun _ l => regular v (by decide) (by omega))
  have q := history v (t:=51) (by decide)
  rw [←Ruler.add] at a q
  exact atEnd a q

theorem State.next (h : State x j b) : State (run x 68) (j-10) b := by
  cases b
  · exact low h
  exact high h

theorem State.repeat (h : State x j b) (m : Nat) : State (run x (68*m)) (j-10*↑m) b := by
  induction m with
  | zero => simpa [run]
  | succ m ih =>
    rw [show 68*(m+1)=68*m+68 by omega,run_add,show j-10*↑(m+1)=j-10*↑m-10 by omega]
    exact ih.next

theorem State.read (h : State x j b) (m : Nat) :
    run x (68*m) (j+11-10*↑m)=b := by
  rw [show j+11-10*↑m=j-10*↑m+11 by omega]
  exact (h.repeat m).bit

end Rule30.HiddenTile.Rail
