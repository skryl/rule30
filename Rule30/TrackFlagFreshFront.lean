import Rule30.TrackFlagPocketResult

/-! Start watching one ordinary cell at any tick r. The front
detector sees exactly those successful trials whose five-bit
opening begins at or after r. -/
namespace Rule30.TrackPairRead.Fresh
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Walk.Feed (date)
open TrackFlag.Glide (P)
open TrackFlag.Slate (matchAt)
open Solo (finish view Stamp)
open Single (mark report)
set_option Elab.async false
set_option maxHeartbeats 2100000

def fromTick (f : Nat → Bool) (r t : Nat) := f (r+t)

variable {p : CTS.Program} {w : Word} {r e u v t : Nat} {f : Nat → Bool}

theorem shifted : mark (fromTick f r) u ↔ 2≤u ∧ mark f (r+u) := by
  unfold mark fromTick
  by_cases d : 2≤u
  · rw [show r+u-2=r+(u-2) by omega,show r+u-1=r+(u-1) by omega,
      Nat.add_assoc r u 1,Nat.add_assoc r u 2]
    simp only [d,show 2≤r+u by omega,true_and]
  simp [d]

theorem lifted (h : report (fromTick f r) v) : report f (r+v) := by
  obtain ⟨m,u,b,l,k,s⟩ := h
  refine ⟨(shifted.mp m).2,r+u,(shifted.mp b).2,by omega,by rwa [Nat.add_sub_add_left],?_⟩
  intro i g y
  have d := s (i-r) (by omega) (by omega)
  rwa [fromTick,Nat.add_sub_of_le (by omega : r≤i)] at d

theorem available (a : Stamp p) (g : matchAt (P p) w e) (h : r+4≤date p e)
    (v : Nat) (k : r+v=finish p e+1) :
    report (fromTick (view p ((Queue.code p).row w)) r) v := by
  have s := Solo.big g.1
  have m : finish p e=date p e+Solo.span e := rfl
  unfold Solo.span at m
  have y := Solo.openMark a.1 g.1 g.2 (Solo.aligned a.1 g.1 g.2 (Solo.fixed a g.1 g.2))
  refine ⟨shifted.mpr ⟨by omega,by rw [k];exact Solo.closeMark a.1 g.1 g.2⟩,
    date p e-2-r,shifted.mpr ⟨by omega,by rwa [Nat.add_sub_of_le (by omega : r≤date p e-2)]⟩,
    by omega,by omega,?_⟩
  intro i l b
  by_cases j : date p e≤r+i
  · exact Solo.quiet g.1 g.2 _ j (by omega)
  rw [fromTick,show r+i=date p e-2+1 by omega]
  exact y.2.2.2.2.1

theorem needed (a : Stamp p)
    (h : report (fromTick (view p ((Queue.code p).row w)) r) v) :
    ∃e,matchAt (P p) w e ∧ r+4≤date p e ∧ r+v=finish p e+1 := by
  obtain ⟨e,g,y,m,k⟩ := Solo.exact a.1 (lifted h)
  obtain ⟨_,u,l,d,_,_⟩ := h
  have q := Solo.room p e
  refine ⟨e,⟨g,y⟩,?_,k⟩
  have tg := (shifted.mp l).2.2.2.2.1
  have low := l.1
  by_cases z : date p e≤r+u
  · have ok := Solo.quiet g y (r+u) z (by omega)
    rw [ok] at tg;contradiction
  by_cases b : r+u=date p e-2+1
  · rw [b,m.2.2.2.2.1] at tg;contradiction
  omega

theorem detected (a : Stamp p) (w : Word) (r t : Nat) :
    Single.Reader.hit (fromTick (view p ((Queue.code p).row w)) r) t=true ↔
      ∃e,matchAt (P p) w e ∧ r+4≤date p e ∧ r+t=finish p e+3 := by
  rw [Single.Reader.atTick]
  constructor
  · rintro ⟨l,h⟩
    obtain ⟨e,g,y,k⟩ := needed a h
    exact ⟨e,g,y,by omega⟩
  rintro ⟨e,g,y,k⟩
  have f : date p e≤finish p e := Nat.le_add_right ..
  exact ⟨by omega,available a g y _ (by omega)⟩

end Rule30.TrackPairRead.Fresh
