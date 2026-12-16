import Rule30.CompassBellApertureSevenSoundPortRivetAbacusSlots

/-! Exact tapes through the creation of the final survivor.
Both the optional leading zeros and the per-block writes come
from moving raw sites. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Abacus
open Compass.Pulse (Word)
open Tally (Data)

variable {x : Row} {p : Data} {w : Word} {m i k t : Nat}

theorem atBlock (p : Data) (w : Word) (l : i<w.length) (v : k<7) :
    (current p w (start i+k)).tape=
      lane w[i] (pack (w.drop (i+1)) ++ fan p ++ zeros i) k := by
  have a : w.take i ++ w[i]::w.drop (i+1)=w := by
    rw [←List.drop_eq_getElem_cons l,List.take_append_drop]
  have z := interior p (w.take i) (w.drop (i+1)) w[i] v
  rw [a,List.length_take,Nat.min_eq_left (by omega)] at z
  rw [z]
  rfl

theorem displayed (r : Primary x p w.length t) (v : Flags x w t)
    (a : 0<k) (l : k≤start w.length) :
    earlyView x w.length t k=(current p w k).tape := by
  rw [earlyView]
  split
  · rename_i g
    rw [r.head v a g,initial _ _ (by omega)]
    rfl
  split
  · rename_i g
    have q : (k-3)/7<w.length := by unfold start at g;omega
    have z := atBlock p w q (k:=(k-3)%7) (by omega)
    rw [show start ((k-3)/7)+(k-3)%7=k by unfold start;omega] at z
    rw [z,r.frames v q]
  have e : k=start w.length := by omega
  rw [if_pos e,e,staging,r.fan,v.store (by omega),rear]
  rfl

theorem chosen (r : Select x p w.length t) (v : Flags x w t)
    (h : Good w.length) (a : start w.length<k) (l : k<release w.length) :
    earlyView x w.length t k=(current p w k).tape := by
  obtain ⟨g,z,_⟩ := writes p w (by have := h.1;omega)
  rw [earlyView,if_neg (by unfold start at a;omega),if_neg (by omega),if_neg (by omega)]
  split
  · rename_i e
    rw [e,r.first v,g]
    rfl
  rw [show k=start w.length+2 by unfold release at l;omega,r.second v,z]
  rfl

theorem Install.early (h : Install x p w) (v : Good w.length) (l : k<release w.length) :
    let t:=time w.length k
    earlyView (run x t) w.length t k=(current p w k).tape := by
  dsimp only
  have g := through v (k:=k) (by unfold finish;omega)
  by_cases q : k=0
  · rw [q,atStart]
    exact h.inputView
  by_cases b : k≤start w.length
  · obtain ⟨r,c⟩ := atRead (k:=k) (by omega) b
    rw [r] at g ⊢
    exact displayed (h.read g) (h.flags g c) (by omega) b
  obtain ⟨r,c⟩ := atWrite w.length (k-start w.length) (by omega) (by unfold release at l;omega)
  rw [show start w.length+(k-start w.length)=k by omega] at r
  rw [r] at g ⊢
  exact chosen (h.select g) (h.flags g c) v (by omega) l

end Abacus

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
