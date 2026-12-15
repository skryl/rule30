import Rule30.DoubleTapePentRadixFifo

/-!
A single read site sees the two newly written pins in order,
even after changing either pin and any free eastern sites.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo
open Two.Feedback Control Routing.Op Rule30.Packet Rule30.Plan.Packed
set_option Elab.async false

private def older (b : Bits) := [1552441,1880121,503865,569401][idx b]!
private def newer (b : Bits) := [19495,248871,281639,445479][idx b]!
private def path (b : Bits) := Stride.parse (if idx b=0 then "31" else "13")

private theorem trace (b : Bits) :
    let u := join 1 19 402597 (next b)
    Stride.checkSteps (older b) 20 25 u (Stride.parse "3")=true ∧
    Stride.checkSteps (newer b) 19 25 u (path b)=true ∧
    Stride.elapsed (path b)=4 ∧
    (older b).testBit 19=b.1 ∧ (newer b).testBit 18=b.2 := by
  rcases b with ⟨l,r⟩;decide +revert +kernel

variable {x y z : Row} {b : Bits}

theorem run_face (z : Row) (t : Nat) (j : Int) : run (face z) t j=run z (1+t) (j-1) := by
  have h : face z=shift (run z 1) (-1) := by
    funext i
    rw [face,Five.Guarded.after,shift,Ruler.frame,shift]
    congr 1;omega
  rw [h,run_add]
  change run (fun i => run z 1 (i+ -1)) t j=_
  exact Recurrent.translate _ _ _ _

theorem Pending.read (h : Pending z y b) : run z 4 2=b.1 ∧ run z 5 2=b.2 := by
  have s : Dense.safe 402597=true := by decide +kernel
  have a : Has (face z) (-19) 19 402597 :=
    (readied (y:=Dense.load [140453] y) (Dense.shielded s) h.tape).1
  obtain ⟨l,r,t,u,v⟩ := trace b
  have m := Stride.sound (a.append h.enter) l
  have n := Stride.sound (a.append h.enter) r
  rw [t] at n
  have p : run (face z) 3 3=b.1 := (m 19 (by decide)).symm.trans u
  have q : run (face z) 4 3=b.2 := (n 18 (by decide)).symm.trans v
  rw [run_face] at p q
  exact ⟨p,q⟩

theorem Pending.fifo (h : Pending z y b) :
    run z 4 2=z 0 ∧ run z 5 2=z 3 := by
  rw [h.raw.1,h.raw.2,h.read.1,h.read.2]
  exact ⟨rfl,rfl⟩

theorem Pending.causal (h : Pending z y b) (right : Bool) :
    let r := Recurrent.toggle z (pin right)
    (∀ j, r j≠z j ↔ j=pin right) ∧
    (run r 4 2=run z 4 2 ↔ right=true) ∧
    (run r 5 2=run z 5 2 ↔ right=false) ∧
    result (flip right b)≠result b ∧
    Five.Held (Recurrent.frame (face r) 2) y (result (flip right b)) := by
  have g := h.edit right
  refine ⟨Recurrent.toggle_one _ _,?_,?_,?_,g.answer⟩
  · rw [g.read.1,h.read.1]
    cases right <;> simp [flip]
  · rw [g.read.2,h.read.2]
    cases right <;> simp [flip]
  intro e
  have u := distinct e
  rcases b with ⟨l,r⟩
  cases right <;> simp [flip] at u

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo
