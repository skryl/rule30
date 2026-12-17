import Rule30.TrackQuorumPursuitMask

/-! An all-input first-hit obstruction for any calendar of period
at most ten thousand choosing between sites zero and one. -/
namespace Rule30.TrackQuorum.Pursuit.Conflict
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {x : Row} {s : Nat → Int} {k p : Nat}

def AlarmAt (x : Row) (s : Nat → Int) (t : Nat) :=
  run x t (s t)=true ∧ run x (t+1) (s (t+1))=true

def Report (x : Row) (s : Nat → Int) :=
  ∃t : Nat,64≤t ∧ t<11385 ∧ AlarmAt x s t

theorem left (b : Centered x) (p : Pair s 0 64) (n : ¬Report x s)
    (a : west.testBit k=true) : 64≤k ∧ s k=1 := by
  obtain ⟨h,l,r⟩ := chosen (m:=15) (v:=2) (n:=11385) b (by decide) a
  refine ⟨h,?_⟩
  have v : run x k (-1)=false := r 0 (by decide) (by decide)
  have w : run x k 0=true := r 1 (by decide) (by decide)
  have y : run x k 1=false := r 2 (by decide) (by decide)
  have z : run x k 2=false := r 3 (by decide) (by decide)
  rcases p k h with g|g
  · apply False.elim
    refine n ⟨k,h,l,by rw [g,w],?_⟩
    rcases p (k+1) (by omega) with e|e
    · rw [e,run,step,localRule,Int.zero_sub,v,w];rfl
    rw [e,Int.zero_add,run,step,localRule,Int.sub_self,w,y,show (1:Int)+1=2 by decide,z];rfl
  exact g

theorem right (b : Centered x) (p : Pair s 0 64) (n : ¬Report x s)
    (a : east.testBit k=true) : 64≤k ∧ s k=0 := by
  obtain ⟨h,l,r⟩ := chosen (m:=7) (v:=4) (n:=11385) b (by decide) a
  refine ⟨h,?_⟩
  have v : run x k (-1)=false := r 0 (by decide) (by decide)
  have w : run x k 0=false := r 1 (by decide) (by decide)
  have y : run x k 1=true := r 2 (by decide) (by decide)
  rcases p k h with g|g
  · exact g
  apply False.elim
  refine n ⟨k,h,l,by rw [g,Int.zero_add,y],?_⟩
  rcases p (k+1) (by omega) with e|e
  · rw [e,run,step,localRule,Int.zero_sub,v,w,Int.zero_add,y];rfl
  rw [e,Int.zero_add,run,step,localRule,Int.sub_self,w,y];rfl

theorem forced (b : Centered x) (a : Pair s 0 64) (e : Periodic s 64 p)
    (l : p≤10000) : Report x s := by
  apply Classical.byContradiction
  intro z
  have r : 1≤p := e.1
  have h : Periodic s 64 (max p 2) := by
    by_cases j : 2≤p
    · rwa [Nat.max_eq_left j]
    rw [Nat.max_eq_right (by omega)]
    have f (t : Nat) (u : 64≤t) : s (t+1)=s t := by simpa [show p=1 by omega] using e.2 t u
    exact ⟨by decide,fun t u => (f (t+1) (by omega)).trans (f t u)⟩
  obtain ⟨t,u|u⟩ := obstacle (max p 2) (by omega) (by omega)
  · have d := left b a z u.1
    have v := right b a z u.2
    have := h.2 t d.1
    omega
  have d := right b a z u.1
  have v := left b a z u.2
  have := h.2 t d.1
  omega

theorem universal {n : Nat} (M : Fin n → Two.Instr (Fin n)) (v : Two.Config (Fin n))
    (a : Pair s 0 64) (e : Periodic s 64 p) (l : p≤10000) :
    Report (Track.Fixed.encoding.row (Track.Fixed.input M v)) s ∧
    Report (Track.Twin.Fixed.row M v) s :=
  ⟨forced (physical Track.Fixed.P _ (Nat.le_trans (by decide) Header.fixedSize)) a e l,
    forced (physical Track.Twin.Fixed.P _ (Nat.le_trans (by decide) room)) a e l⟩

end Rule30.TrackQuorum.Pursuit.Conflict
