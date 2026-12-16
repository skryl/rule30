import Rule30.PentaTollPrintResume

/-! The new packet departs normally, exposing exactly the
answer selected by the changed raw operand. No other pass
changes its report. -/
namespace Rule30.Penta.Toll.Chart
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home (period)
open Binary (state edge)
set_option Elab.async false

theorem forward (x : Row) (i : Nat) (j : Bool) (n : Nat) :
    edge x i j.toNat (period*i+10010+n)=run (edge x i j.toNat (period*i+10010)) n := by
  exact edge.resumes _ (by unfold Binary.date;cases j <;> simp) _

theorem wire (z : Nat → Table) (v : Data) (i : Nat) (j : Bool) :
    edge (board z v) i j.toNat (Wire.date i) Wire.site=(z i).flag (changed (v i) j) := by
  have q := (Splice.Signal.pulse (issued z v i j)).1
  rw [Fir.view_run,Fir.view,←forward] at q
  exact q

theorem departure (z : Nat → Table) (v : Data) (i : Nat) (j : Bool) :
    let m := edge (board z v) i j.toNat
    Boarding (fixed (m (depart i))) (supply (prog z v) (i+1))
      (state ((z i).flag (changed (v i) j))) := by
  have u := Splice.Signal.delivered (issued z v i j)
  have g := Wire.done (c:=(z i).flag (changed (v i) j)) u
  have q := egress (y:=flight (supply (prog z v) (i+1))) g
  have a (x : Row) : Splice.turn x=drift x 65 (-27) := by
    funext k
    rw [Splice.turn,coordinate]
    congr 1;omega
  rw [a,more,more,drift,Fir.view_run,←forward] at q
  have e (x : Row) : Fir.view (Fir.view x (-4620)) (-27+(-60 + -33))=fixed x := by
    funext k
    rw [fixed,Fir.view,Fir.view,Fir.view]
    congr 1;omega
  rw [e] at q
  exact q

theorem impact (z : Nat → Table) (v : Data) (i : Nat) (j : Bool) (t : Nat) :
    let m := edge (board z v) i j.toNat
    (plate.fires (m t) ↔ ∃k,t=anchor k ∧
      (z k).flag (if k=i then changed (v k) j else v k)=true) ∧
    (sparse m t ↔ plate.fires (m t)) := by
  let b := (z i).flag (changed (v i) j)
  have h : Redirect (board z v) (edge (board z v) i j.toNat) (prog z v)
      (reg z v) i (Binary.date i j.toNat) (suffix z v i b) := by
    refine ⟨starts z v,runs z v,?_,?_,fun _ l _ => edge.resumes _ l _,
      departure z v i j,restores z v i b⟩
    · unfold Binary.date depart
      cases j <;> simp
    intro k l
    rw [edge,if_pos l]
  have q := h.spatial t
  refine ⟨q.trans ?_,(h.screen.taps t).trans q.symm⟩
  simp only [history,Binary.marked]
  refine exists_congr (fun k => and_congr_right (fun _ => ?_))
  by_cases e : k=i
  · rw [e,if_pos rfl,if_pos rfl]
  rw [if_neg e,if_neg e]

end Rule30.Penta.Toll.Chart
