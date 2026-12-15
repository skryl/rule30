import Rule30.Quad.GliderPulseSeam

/-! The waiting branch stays silent through the receiver boundary
and throughout the infinite periodic continuation. -/
namespace Rule30.Quad.Glider.Pulse
open Packet Ruler Plan.Packed
open Tally (program deck elapsed count)
open Threshold (seed source edge top time idle pause)
open Branch (Block)

variable {x : Row} {t s : Nat} {w : Block}

theorem reconstruct (u : Has (run x t) (-1768) 3564 (seam >>> 1771))
    (h : ∀ k : Int,k<14 → run x (t+1782) k=Latched.seed false k) :
    Has (run x t) (-3539) 5335 seam := by
  have z : Has (frame (run x t) 1782) (-3539) 1771 (evolve seam 1782) := by
    intro i hi
    rw [frame,←run_add,show -3539+↑i+↑(1782:Nat)=(-1757:Int)+↑i by omega,h _ (by omega)]
    exact lower ⟨i,hi⟩
  exact Threshold.reconstruct z u

theorem sampleLate (u : Has (run x t) (-3539) 5335 seam)
    (h : Latched.Ready (run x (t+1782)) false 0) (d : Nat) :
    run x (t+1771+d) (-1757)=dark d := by
  rw [dark]
  split
  next e =>
    have z := after u (1771+d) (m:=11-d+1) (by omega) (11-d) (by omega)
    rw [frame,←run_add,show -3539+↑(11-d:Nat)+↑(1771+d:Nat)= -1757 by omega,
      ←Nat.add_assoc] at z
    exact z.symm
  have z := (h.run (d-11)).1 1757
  rw [←run_add,show t+1782+(d-11)=t+1771+d by omega] at z
  exact z

theorem silent (u : Has (run x t) (-1768) 3564 (seam >>> 1771))
    (h : ∀ k : Int,k<14 → run x (t+1782) k=Latched.seed false k)
    (e : t≤s) : ¬signal x s := by
  have z := reconstruct u h
  by_cases small : s<t+1771
  · have g : Has (frame x t) (-3539-↑t) 5335 seam := by
      intro i b
      rw [frame,show -3539-↑t+↑i+↑t=(-3539:Int)+↑i by omega]
      exact z _ b
    exact cone g (by omega) noneHere e small
  have r : Latched.Ready (run x (t+1782)) false 0 := by
    apply Latched.start
    · intro i
      rw [h _ (by omega),Latched.seed,if_pos (by omega),show (- -(i:Int)).toNat=i by omega]
    intro i hi g
    rw [h _ (by omega),Latched.seed,if_neg (by omega)]
  intro f
  apply still (s-(t+1771))
  intro i
  rw [←sampleLate z r,show t+1771+(s-(t+1771)+i.val)=s+i.val by omega]
  exact f i

theorem capture (n : 3≤w.length) (h : 84≤count (program w) w.length)
    (last : program w (w.length-1)=pause) (g : t+1782=time w.length) :
    Has (run (seed w) t) (-1768) 3564 (seam >>> 1771) := by
  have a := Threshold.span (program w) (w.length-1) w.length (by omega)
  have z := Tally.offset (program w) w.length
  have v := Threshold.prepared w (w.length-1) t (by unfold time at g;omega)
  have e : t%46=12 := by unfold time at g;omega
  have c (i : Nat) (f : i=0 ∨ i=1) :
      deck (Tally.tail (program w) (w.length-1)) i=idle := by
    rcases f with rfl|rfl
    · change (program w (w.length-1+0)).first=_
      rw [Nat.add_zero,last];rfl
    change (program w (w.length-1+0)).second=_
    rw [Nat.add_zero,last];rfl
  have b := v 1
  have d := v 0
  rw [show Tally.slot (source w.length-5048*↑(w.length-1:Nat)) 1=edge w.length by
      unfold Tally.slot source edge time;omega,c 1 (by omega),Tally.tile_eq (u:=12) e] at b
  rw [show Tally.slot (source w.length-5048*↑(w.length-1:Nat)) 0=edge w.length+2524 by
      unfold Tally.slot source edge time;omega,c 0 (by omega),Tally.tile_eq (u:=12) e] at d
  have l := (b.append d).replace (m:=3564) (by decide) upper
  intro i hi
  have p := (l i hi).trans (Threshold.high w t _ (by omega)).symm
  rwa [frame,show edge w.length+↑i+↑t= -1768+↑i by unfold edge;omega] at p

theorem delayed (n : 3≤w.length) (h : 84≤count (program w) w.length)
    (last : program w (w.length-1)=pause) : ¬seen (seed w) := by
  rintro ⟨t,f⟩
  by_cases g : t+1782≤time w.length
  · exact before h g f
  have e : time w.length-1782+1782=time w.length := by unfold time;omega
  apply silent (capture n h last e) _ (by omega) f
  rw [e]
  exact Threshold.closure w (by omega)

end Rule30.Quad.Glider.Pulse
