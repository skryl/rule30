import Rule30.PentaInputPass

/-! No finite station patch is required. A high in place of a low
on the ordinary 26-lane supplies the entire launch pattern. -/
namespace Rule30.Penta.Slant.Difference.Input
open HiddenTile
open HiddenTile.Pace hiding phase
open HiddenTile.Pace.Piece
set_option Elab.async false

def ground (t : Nat) : Row := fun i => reading i t
def anchor (m : Nat) : Int := 10*↑m-70
def port (m : Nat) : Int := anchor m+89
def shot (m : Nat) : Row := fun i =>
  if i=port m then true else lane false 0 (i-anchor m)

def Aligned (s m : Nat) := 7≤m ∧ s%17=0 ∧ (anchor m-↑s-90)%26=0
def date (s m : Nat) := s+136+68*m

theorem grounds (t : Nat) : step (ground t)=ground (t+1) := by
  funext i
  unfold ground reading
  rw [step,lane_next,
    show i-↑(t+1)-90=i-1-↑t-90 by omega,
    show i-1-↑t-90+1=i-↑t-90 by omega,
    show i-1-↑t-90+2=i+1-↑t-90 by omega]

variable {s m t : Nat}

theorem Aligned.phase (a : Aligned s m) (u : Nat) (i : Int) :
    lane false u (i-anchor m)=ground (s+u) (i+↑u) := by
  unfold Aligned at a
  unfold ground reading lane clock
  rw [show (s+u)%17=u%17 by omega,
    show (i+↑u-↑(s+u)-90)%26=(i-anchor m)%26 by omega]

theorem Aligned.low (a : Aligned s m) : ground s (port m)=false := by
  have h := a.phase 0 (port m)
  rw [Int.natCast_zero,Int.add_zero,Nat.add_zero,port,show anchor m+89-anchor m=89 by omega] at h
  exact h.symm.trans (by decide +kernel)

theorem Aligned.high (a : Aligned s m) :
    (fun i => if i=port m then true else ground s i)=shot m := by
  funext i
  have h := a.phase 0 i
  rw [Int.natCast_zero,Int.add_zero,Nat.add_zero] at h
  rw [shot,←h]

theorem Aligned.endPhase (a : Aligned s m) : (date s m)%442=340 := by
  unfold Aligned anchor at a
  unfold date
  omega

theorem patch : ∀ k : Fin 234,
    (if k.val=89 then true else lane false 0 ↑k.val)=(HiddenTile.initial false).testBit k.val := by
  decide +kernel

theorem installed (m : Nat) : Installed (shot m) (anchor m) (track (m+1)) := by
  constructor
  · apply Buffer.flat
    intro i h
    rw [shot,if_neg (by unfold port;omega)]
  intro k h
  simp only [shot,show anchor m+↑k-anchor m=↑k by omega,show (anchor m+↑k=port m)=(k=89) by
    unfold port;apply propext;omega]
  exact patch ⟨k,h⟩

theorem flash (m : Nat) :
    Hot (Ruler.frame (shot m) 136) (anchor m-78) (track m) := by
  have h := (installed m).wake
  rw [track,Balance.blanks,List.replicate_succ,List.cons_append] at h
  rw [show 136=68+68 by decide,Ruler.add]
  exact h.next

theorem Aligned.before (a : Aligned s m) (l : t<136) :
    run (shot m) t (-7)=beat (s+t) := by
  by_cases b : t<68
  · have u := ((installed m).approach t (by omega)).1
    have h := under u (i:=-7-↑t) (by unfold anchor;omega)
      (by unfold Aligned at a;unfold anchor;omega)
    rw [Ruler.frame,Int.sub_add_cancel,a.phase,Int.sub_add_cancel] at h
    exact h
  have f := untouched (t:=t-68) (installed m).wake (by omega)
  rw [←Ruler.add,show 68+(t-68)=t by omega,Ruler.frame,
    show anchor m-10*↑(m+1)+5-↑(t-68)+↑t= -7 by unfold anchor;omega] at f
  have z := a.phase t (-7-↑t)
  rw [Int.sub_add_cancel] at z
  rw [f,show beat (s+t)=ground (s+t) (-7) by rfl,←z,lane,lane,clock,clock,
    show (t-68)%17=t%17 by omega,
    show (-10*↑(m+1)+5-↑(t-68):Int)= -7-↑t-anchor m by unfold anchor;omega]

end Rule30.Penta.Slant.Difference.Input
