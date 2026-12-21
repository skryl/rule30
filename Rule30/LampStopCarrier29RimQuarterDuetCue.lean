import Rule30.LampStopCarrier29RimQuarterDuetEdit

/-! The pair remains writable at every earlier 464-tick recurrence, with the entire pending count and eventual command preserved. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet

def periods (j : Nat) := (List.range (464*j)).map fun i => beat (89+i)

structure Cue (x : Row) (n r : Nat) (b e : Bool) (s : State) : Prop where
  data : At x n 136 s
  pause : Shows x n (periods r)
  fresh : Shows (frame x (464*r)) n (marker b e)

variable {x y : Row} {n k j r : Nat} {b d e : Bool} {s : State}

theorem cue (a : Report x n d k) (h : At (frame x (base d)) n 136 s)
    (l : lag d k=4*r) :
    Cue (frame x (base d)) n r (odd k) (lowBit d k) s := by
  refine ⟨h,?_,?_⟩
  · intro i z
    have v : i<464*r := by simpa [periods] using z
    simp only [periods,List.getElem_map,List.getElem_range]
    rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
    exact (a.silent _ (by unfold departure;omega)).trans
      (beat_congr (by unfold shift base;cases d <;> simp <;> omega))
  rw [←Ruler.add,show base d+464*r=departure d k by unfold departure;omega]
  exact a.fresh

theorem Cue.next (a : Cue x n (r+1) b e s) :
    Cue (frame x 464) n r b e (cycle s) := by
  constructor
  · apply advance a.data
    intro i z
    have l : i<464 := by simpa [four] using z
    have h := a.pause i (by simp [periods];omega)
    simp only [periods,four,List.getElem_map,List.getElem_range] at h ⊢
    exact h
  · intro i z
    have l : i<464*r := by simpa [periods] using z
    have h := a.pause (464+i) (by simp [periods];omega)
    simp only [periods,List.getElem_map,List.getElem_range] at h ⊢
    rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
    exact h.trans (beat_congr (by omega))
  rw [←Ruler.add,show 464+464*r=464*(r+1) by omega]
  exact a.fresh

theorem Cue.wait (a : Cue x n r b e s) (l : j≤r) :
    Cue (frame x (464*j)) n (r-j) b e (rounds s j) := by
  induction j with
  | zero => rw [Nat.mul_zero,Ruler.origin,Nat.sub_zero];exact a
  | succ j ih =>
    have u := ih (by omega)
    rw [show r-j=r-(j+1)+1 by omega] at u
    rw [Nat.mul_succ,Ruler.add,rounds_step]
    exact u.next

theorem Cue.reads (a : Cue x n r b e s) (l : j≤r) :
    read (frame x (464*j)) n=rounds s j := (a.wait l).data.reads

theorem Cue.opened (a : Cue x n r b e s) :
    Ready (frame x (464*r)) n b e 0 (rounds s r) :=
  ⟨(a.wait (Nat.le_refl _)).data,by simpa [tail] using a.fresh⟩

theorem Cue.reuse (a : Cue x n r b e s) (l : Keep y x n) :
    Cue y n r b e (read y n) := by
  refine ⟨a.data.renew l,l.shows a.pause,?_⟩
  have k : Keep (frame y (464*r)) (frame x (464*r)) n := by
    intro i g
    exact Ruler.same (a:=-↑(n+7:Nat)) (fun j h => l j (by omega)) _ _ (by omega)
  exact k.shows a.fresh

theorem Cue.changed (a : Cue x n r b e s) :
    Cue (Register.flip x n) n r b e (switch s) := by
  have v := a.reuse (invert _ _)
  rwa [inversion,a.data.reads] at v

theorem Cue.later (a : Cue x n r b e s) (l : j≤r) :
    let z := Register.flip (frame x (464*j)) n
    Ready (frame z (464*(r-j))) n b e 0 (rounds (switch (rounds s j)) (r-j)) :=
  (a.wait l).changed.opened

theorem Cue.altered (a : Cue x n r b e s) (l : j<r) :
    let z := Register.flip (frame x (464*j)) n
    (read (frame z 464) n).pair=(read (frame x (464*(j+1))) n).pair+2 := by
  have h := (a.wait (Nat.le_of_lt l)).changed
  rw [show r-j=r-(j+1)+1 by omega] at h
  have c : ∀q : Bool,∀p : Fin 4,
      (cycle (switch ⟨q,p⟩)).pair=(cycle ⟨q,p⟩).pair+2 := by decide +kernel
  dsimp only
  rw [h.next.data.reads,a.reads (by omega),rounds_step]
  exact c _ _

end Adjust.Quarter.Duet
end Rule30.LampStop.Carrier29.Rim
