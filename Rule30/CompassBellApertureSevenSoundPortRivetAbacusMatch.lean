import Rule30.CompassBellApertureSevenSoundPortRivetAbacusTail

/-! All ordinary tapes to first emptiness or forever. On
comparison histories a substitution alters the generated
survivor and the subsequent displays follow that new tape,
including the choices of any later substitutions. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Abacus
open Compass.Pulse (Word)
open Tally (Data unequal)

def finalData (p : Data) (m : Nat) (f : Flips) : Data :=
  (false,parity (unequal p) f (m+1))

def branch (p : Data) (m : Nat) (f : Flips) (k : Nat) : Data :=
  if k<release m then p else
    (false,parity (unequal p) f (min m (k-release m)+1))

def Aligned (x : Row) (p : Data) (w : Word) :=
  ∀k,Covers w.length k p → view (run x) w.length k=(current p w k).tape

variable {x : Row} {p : Data} {w : Word} {m j k : Nat} {f : Flips}

theorem count (p : Data) (m : Nat) (f : Flips) :
    unequal (finalData p m f)=parity (unequal p) f (m+1) := by
  simp [finalData,unequal]

theorem Install.edited (h : Install x p w) (v : Good w.length)
    (f : Flips) (k : Nat) (a : Covers w.length k (finalData p w.length f)) :
    view (movie x w.length f) w.length k=(current (branch p w.length f k) w k).tape := by
  unfold branch
  split
  · exact h.before v f (by omega)
  by_cases b : k<finish w.length
  · obtain ⟨j,rfl⟩ : ∃j : Nat,k=release w.length+j :=
      ⟨k-release w.length,by omega⟩
    have l : j≤w.length := by unfold finish at b;omega
    rw [Nat.add_sub_cancel_left,Nat.min_eq_right l]
    exact h.flying v l (by simp [unequal])
  rw [Nat.min_eq_left (show w.length≤k-release w.length by unfold finish at b;omega)]
  exact h.final v (count p w.length f) (by omega) a

theorem Install.aligned (h : Install x p w) (v : Good w.length) : Aligned x p w := by
  intro k l
  rw [←natural _ v]
  by_cases a : k<release w.length
  · exact h.before v _ a
  by_cases b : k<finish w.length
  · obtain ⟨j,rfl⟩ : ∃j : Nat,k=release w.length+j :=
      ⟨k-release w.length,by omega⟩
    exact h.flying v (by unfold finish at b;omega) (ordinaryParity _ _).symm
  exact h.final v (ordinaryParity _ _).symm (by omega) l

theorem Install.diagnostic (h : Install x p w) (v : Good w.length)
    (f : Flips) (l : j≤w.length) :
    let y:=movie x w.length f
    let k:=release w.length+j
    let b:=place w.length j+50
    let r:=request w.length j
    y r b=(Rule30.step (y (r-1)) b ^^ f j) ∧
    view y w.length k=hold (w.length-j) (!y r b) ∧
    (∀i : Nat,∀a : i<w.length,
      mark (y r) w.length r i 2=w[i] ∧ mark (y r) w.length r i 0=(!w[i])) := by
  dsimp only
  have a := h.stored v f l
  refine ⟨by simpa using edit (x:=x) (f:=f) v l (place w.length j+50),?_,
    fun i u=>⟨(a i u).right,(a i u).left⟩⟩
  simp only [view,Abacus.read,atRequest l,if_neg (show ¬release w.length+j<release w.length by omega),
    if_pos (show release w.length+j<finish w.length by unfold finish;omega),
    Nat.add_sub_cancel_left,flight,hold,a.store (i:=j) (n:=w.length-j) (by omega)]

theorem Install.actual (h : Install x p w) (v : Good w.length) :
    Tally.Verdict (run x) (periods w.length) (unequal p) := by
  have r := h.verdict v ordinary
  rw [natural x v,ordinaryParity] at r
  exact r

theorem Install.first (h : Install x p w) (v : Good w.length) (g : halt p w) :
    CTS.halted (current p w (finish w.length)) ∧
    (∀k<finish w.length,¬CTS.halted (current p w k)) ∧
    view (run x) w.length (finish w.length)=[] ∧
    Meter.Thirteen.FirstAt (fun t=>Sound.alarmBit.fires (run x t))
      (time w.length (finish w.length)) ∧
    Meter.Thirteen.FirstAt (Meter.Thirteen.alarm (run x)) (Abacus.first w.length+19) := by
  have u := (outcome _ _ v).mp g
  have e := terminal v u
  have a := h.actual v
  rw [u] at a
  change Tally.Ring _ _ at a
  rw [coincides,show Abacus.first w.length=30+13*periods w.length by unfold Abacus.first periods reach;omega,
    show 30+13*periods w.length+19=49+13*periods w.length by omega]
  exact ⟨e.1,e.2,(h.aligned v _ (.inl (by omega))).trans e.1,a.horizontal,a.vertical⟩

end Abacus

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
