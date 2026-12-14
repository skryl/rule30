import Rule30.CompassIdentify
import Rule30.CompassSilence

/-!
A single stationary pattern reports one answers only when the
next k commands are the designated label. It suppresses all other
ones, including intermediate writes. It has no external clock.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
open Motion (Tape)
open FastReturn (Agree)

def window (u : Tape) (m : Nat) : Detector :=
  ⟨296-m,List.ofFn (fun i : Fin (m+1) =>
    if i.val=m then true else u (m-1-i.val)),by simp⟩

def track (u : Tape) (k : Nat) := window (before u) (k+1977)
def label (q : Program) (k : Nat) := track (build q Schedule.bare 0 k) (depth k)

variable {p q : Program} {u v : Tape} {x : Row} {k n i w : Nat} {o : Command}

theorem window_eq {m : Nat} : (window u m).fires x ↔
    x 296=true ∧ ∀ d<m, x (295-d)=u d := by
  constructor
  · intro h
    have e := h ⟨m,by simp [window]⟩
    simp only [window,List.get_eq_getElem,List.getElem_ofFn,if_true,Int.sub_add_cancel] at e
    refine ⟨e,fun d hd => ?_⟩
    have r := h ⟨m-1-d,by simp [window];omega⟩
    simp only [window,List.get_eq_getElem,List.getElem_ofFn,if_neg
      (show m-1-d≠m by omega)] at r
    rwa [show (296:Int)-m+↑(m-1-d:Nat)=295-d by omega,
      show m-1-(m-1-d)=d by omega] at r
  rintro ⟨e,r⟩ d
  have a := d.isLt
  simp only [window,List.length_ofFn] at a
  simp only [window,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rename_i h
    rw [h,Int.sub_add_cancel,e]
  rw [show (296:Int)-m+↑d.val=295-↑(m-1-d.val:Nat) by omega,r _ (by omega)]

theorem track_eq : (track u k).fires x ↔
    x 296=true ∧ ∀ d<k+1977, x (295-d)=before u d := window_eq

theorem track_in (h : (track u k).fires x) : detector.fires x := by
  obtain ⟨e,r⟩ := track_eq.mp h
  have a : Active sample (contact false u) (start (sample.load u) 0) := start_ready _ _
  refine fires.mpr ⟨?_,e⟩
  intro d hd
  have b := a.mark d hd
  rw [show (-1681:Int)+d=295-↑(1976-d:Nat) by omega,a.left] at b
  rw [show (-1681:Int)+d=295-↑(1976-d:Nat) by omega,r _ (by omega)]
  exact b

theorem Active.track (a : Active o (contact false u) x) :
    (Write.track v k).fires (run x 953) ↔ run x 953 296=true ∧ Agree u v k := by
  rw [track_eq,←before_eq]
  exact and_congr_right fun _ =>
    ⟨fun h d hd => (a.left d).symm.trans (h d hd),fun h d hd => (a.left d).trans (h d hd)⟩

theorem short_label (p q : Program) (k w : Nat) (lt : i<n) :
    (label q k).fires (run (short p n w) (2634*i+953)) ↔
      answer p (startWord w) i=true ∧ k≤n-(i+1) ∧ Matches p (i+1) q 0 k := by
  have h := (runFinite p (finish n) n w i (by omega)).1
  rw [show n-i=n-(i+1)+1 by omega,build] at h
  have a : Active (p i) (contact false (build p (finish n) (i+1) (n-(i+1))))
      (epoch (short p n w) i) := h
  rw [label,run_add,←epoch,a.track,match_finite]
  rw [epoch,←run_add,(short_active p w lt).observe.2.2.2.2.2.1]

theorem forever_label (p q : Program) (k w i : Nat) :
    (label q k).fires (run (start (tape p 0) w) (2634*i+953)) ↔
      answer p (startWord w) i=true ∧ Matches p (i+1) q 0 k := by
  have h := (runForever p w i).1
  rw [fixed _ i] at h
  have a : Active (p i) (contact false (tape p (i+1))) (epoch (start (tape p 0) w) i) := h
  rw [label,run_add,←epoch,a.track,match_forever]
  rw [epoch,←run_add,(infinite p w i).observe.2.2.2.2.2.1]

theorem labeled (p q : Program) (n k w t : Nat) :
    (label q k).fires (run (short p n w) t) ↔
      ∃ i, i+k<n ∧ t=2634*i+953 ∧ answer p (startWord w) i=true ∧ Matches p (i+1) q 0 k := by
  constructor
  · intro h
    obtain ⟨i,lt,rfl,b⟩ := (reportsShort p n w t).mp (track_in h)
    obtain ⟨_,le,eq⟩ := (short_label p q k w lt).mp h
    exact ⟨i,by omega,rfl,b,eq⟩
  rintro ⟨i,lt,rfl,b,e⟩
  exact (short_label p q k w (by omega)).mpr ⟨b,by omega,e⟩

theorem labeledForever (p q : Program) (k w t : Nat) :
    (label q k).fires (run (start (tape p 0) w) t) ↔
      ∃ i, t=2634*i+953 ∧ answer p (startWord w) i=true ∧ Matches p (i+1) q 0 k := by
  constructor
  · intro h
    obtain ⟨i,rfl,_⟩ := (reportsInfinite p w t).mp (track_in h)
    exact ⟨i,rfl,(forever_label p q k w i).mp h⟩
  rintro ⟨i,rfl,e⟩
  exact (forever_label p q k w i).mpr e

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
