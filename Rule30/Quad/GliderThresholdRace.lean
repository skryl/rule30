import Rule30.Quad.GliderThresholdInput

/-! A late signal gives the latch control. An early one crosses the
stationary site during the program. The observer is the same on both. -/
namespace Rule30.Quad.Glider.Threshold
open Ruler Packet
open Branch (Block)
open Tally (program Machine deck elapsed count)

theorem span (p : Tally.Program) (i l : Nat) (h : i≤l) :
    elapsed p l≤elapsed p i+3910*(l-i) := by
  induction l with
  | zero => simp [show i=0 by omega]
  | succ l ih =>
    by_cases e : i=l+1
    · rw [e];omega
    have b : (p l).ticks≤3910 := by
      cases p l with
      | test a c | sense a c => cases a <;> cases c <;> decide
      | _ => decide
    rw [elapsed]
    have := ih (by omega)
    omega

variable {w : Block} {t i : Nat}

theorem prepared (w : Block) (i t : Nat) (e : t≤elapsed (program w) i) :
    Tally.Bank (frame (top w) t) (source w.length-5048*↑i) t
      (deck (Tally.tail (program w) i)) :=
  ((machine w).run i).atPhase ((machine w).bank.skipOp i) t e

theorem clear (g : t+80≤time w.length) (e : t≤elapsed (program w) i)
    (r : -54-↑t+12<source w.length-5048*↑i) : ¬signal (seed w) t := by
  intro f
  apply waiting (prepared w i t e) r
  intro k
  have z := high w (t+k.val) (-54-↑(t+k.val:Nat)) (by unfold edge;omega)
  rw [frame,frame,Int.sub_add_cancel] at z
  rw [←z]
  exact f k

theorem beforeSeam (_n : 3≤w.length) (h : 84≤count (program w) w.length)
    (g : t+80≤time w.length) : ¬signal (seed w) t := by
  let d := (time w.length-t-56)/5048+1
  have b : d≤w.length := by unfold d time at *;omega
  have a := span (program w) (w.length-d) w.length (by omega)
  have := Tally.offset (program w) w.length
  apply clear (i:=w.length-d) g
  · unfold d time at *
    omega
  unfold d source time at *
  omega

theorem capture (n : 3≤w.length) (h : 84≤count (program w) w.length)
    (g : t+80=time w.length) : Has (run (seed w) t) (-66) 160 (seamWord >>> 68) := by
  have a := span (program w) (w.length-1) w.length (by omega)
  have z := Tally.offset (program w) w.length
  have u := prepared w (w.length-1) t (by unfold time at g;omega) 1
  rw [show Tally.slot (source w.length-5048*↑(w.length-1:Nat)) 1=edge w.length by
      unfold Tally.slot source edge time;omega] at u
  have l := u.replace (m:=160) (by decide)
    (seamHigh _ _ (by unfold time at g;omega))
  intro i e
  have p := (l i e).trans (high w t _ (by omega)).symm
  rwa [frame,show edge w.length+↑i+↑t= -66+↑i by unfold edge;omega] at p

theorem delayed (n : 3≤w.length) (h : 84≤count (program w) w.length) :
    ¬seen (seed w) := by
  rintro ⟨t,f⟩
  by_cases g : t+80≤time w.length
  · exact beforeSeam n h g f
  have e : time w.length-80+80=time w.length := by unfold time;omega
  apply silent (capture n h e) _ t (by omega) f
  rw [e]
  exact closure w (by omega)

theorem crosses (hi : i≤w.length) (a : source w.length-5048*↑i+↑(elapsed (program w) i)= -78) :
    signal (seed w) (elapsed (program w) i) := by
  apply active _ a
  intro k e
  rw [high w _ _ (by have := endSlot w.length;omega)]
  exact ((machine w).run i).ready.mark k e

theorem quietThrough (hi : i≤w.length)
    (a : source w.length-5048*↑i+↑(elapsed (program w) i)= -78)
    (g : t+15640≤elapsed (program w) i) : ¬signal (seed w) t := by
  let d := (elapsed (program w) i-t+36)/5048+1
  have b : d≤i := by unfold d source at *;omega
  have h := span (program w) (i-d) i (by omega)
  apply clear (i:=i-d)
  · unfold time source at *;omega
  · unfold d at *;omega
  unfold d at *;omega

end Rule30.Quad.Glider.Threshold
