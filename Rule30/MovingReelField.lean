import Rule30.MovingReelStock

/-! All preparations with a finite command prefix followed by high
pairs have exactly the same two periodic backgrounds. -/
namespace Rule30.MovingReel
open Routing.Sync (slide Mark Strip undo)

theorem field.mark (s : Int) (t : Nat) (i : Int) :
    ∃ j,i<j ∧ j≤i+14 ∧ Mark (slide (run (field s) t) 1) j := by
  let j := i+1+(s+5*↑t-i-7)%14
  refine ⟨j,by unfold j;omega,by unfold j;omega,?_⟩
  simp only [Mark,slide,←run_add,field.orbit]
  unfold field
  rw [show (s+5*↑t+5*↑(1:Nat)-(j+↑(1:Nat)))%14=10 by unfold j;omega,
    show (s+5*↑t+5*↑(1:Nat)-(j+1+↑(1:Nat)))%14=9 by unfold j;omega,
    show (s+5*↑t+5*↑(1:Nat)-(j+2+↑(1:Nat)))%14=8 by unfold j;omega]
  decide

theorem field.back {s b : Int} {x : Row} {t : Nat}
    (h : ∀ i≤b,run x t i=run (field s) t i) :
    ∀ i≤b-17*↑t,x i=field s i := by
  induction t generalizing b with
  | zero => simpa [run] using h
  | succ t ih =>
    rw [show b-17*↑(t+1:Nat)=b-17-17*↑t by omega]
    apply ih
    intro i l
    obtain ⟨j,u,v,g⟩ := field.mark s t i
    have q (k : Int) (a : k<j+3) :
        slide (run x t) 1 k=slide (run (field s) t) 1 k := by
      rw [slide,slide,←run_add,←run_add]
      exact h _ (by omega)
    have z : Strip (slide (run (field s) t) 1) (slide (run x t) 1)
        (slide (run (field s) t) 1) i (j+3) := ⟨q,fun k _ => q k⟩
    exact (undo z g (by omega)).same i u

variable {x : Row} {p : Pairs} {n : Nat} {a b c d e : Bool}

theorem Ones.fieldAt (h : Ones p n) (g : Live (station x) p a b c)
    (i : Int) (l : i≤ -47593-3*↑n) :
    run x (103081+5*n) i=run (field 12) (103081+5*n) i := by
  let j := i+47572+3*↑n
  have u := ((g.west n).trans h.stocked) j (by unfold j;omega)
  unfold track station at u
  rw [Recurrent.translate,←run_add,show j-3*↑n-47572=i by unfold j;omega,stock,
      if_pos (by unfold j;omega)] at u
  rw [u,field.orbit,field,field,
    show (7-j)%14=(12+5*↑(103081+5*n:Nat)-i)%14 by unfold j;omega]

theorem Ones.common (h : Ones p n) (w : Linked x (program b c d e p) a b c) :
    ∀ i≤ (-47593:Int)-3*↑n-17*↑(103081+5*n:Nat),x i=field 12 i :=
  field.back (h.fieldAt w.live)

theorem backgrounds (a b c d e : Bool) (h : Ones p n) :
    (∀ i≤ (-47593:Int)-3*↑n-17*↑(103081+5*n:Nat),path a b c d e p i=field 12 i) ∧
    (∀ i≥57,path a b c d e p i=false) := by
  refine ⟨h.common (linked a b c (program b c d e p)),?_⟩
  intro i l
  rw [path,layout,if_neg (by omega),if_neg (by omega)]

end Rule30.MovingReel
