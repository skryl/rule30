import Rule30.CompassBellCrestTempoFieldCarryChimeOscillator

/-! The recurring raw column has least period 447663 on either
branch. A smaller repeat would preserve the wrong set of Oak words. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
open Pulse (Word)
open Recur
open Recur.Tag (z data pad tail piece guide fill input stage first second begin block bias phase reg blocks)

open Rule30.HiddenTile

def heard (w : Word) (t : Nat) := Oak.found (run (seed w)) (period*w.length+t)
def play (a : Bool) (i : Nat) := if i%3=1 then !a else a

theorem choice (w : Word) (i : Nat) :
    current w (w.length+i+1)=play (root w) i := by
  rw [value _ _ (by omega),play]
  split <;> split <;> first | rfl | omega

theorem pattern (w : Word) (t : Nat) :
    heard w t ↔ ∃i,t=period*i+9229 ∧ play (root w) i=true := by
  rw [heard,(loaded w).1.signals.read]
  simp only [emits,(loaded w).2]
  constructor
  · rintro ⟨k,h,u⟩
    have z : w.length≤k := by unfold Recur.anchor period at h;omega
    refine ⟨k-w.length,by unfold Recur.anchor at h;unfold period at h ⊢;omega,?_⟩
    rw [←choice,Nat.add_sub_of_le z]
    exact u
  rintro ⟨i,h,u⟩
  rw [←choice] at u
  exact ⟨w.length+i,by unfold Recur.anchor period at *;omega,u⟩

theorem preserves (w : Word) (d : Nat) (h : ∀t,column w (t+d)=column w t)
    {i : Nat} (s : play (root w) i=true) :
    ∃j,period*i+d=period*j ∧ play (root w) j=true := by
  let u := period*i+9229
  have v : heard w u := (pattern w _).mpr ⟨i,rfl,s⟩
  have e : heard w (u+d) := by
    intro j hj
    have r := h (u+j)
    rw [column,column,show u+j+d=u+d+j by omega,←Nat.add_assoc (period*w.length) (u+d) j,←Nat.add_assoc (period*w.length) u j] at r
    exact r.trans (v j hj)
  obtain ⟨j,g,r⟩ := (pattern w _).mp e
  exact ⟨j,by unfold u at g;omega,r⟩

theorem least (w : Word) (d : Nat) (p : 0<d)
    (h : ∀t,column w (t+d)=column w t) : 447663≤d := by
  cases g : root w
  · obtain ⟨i,u,s⟩ := preserves w d h (i:=1) (by rw [g];rfl)
    rw [g,play] at s
    unfold period at u
    split at s <;> first | contradiction | omega
  obtain ⟨i,u,s⟩ := preserves w d h (i:=0) (by rw [g];rfl)
  obtain ⟨j,v,q⟩ := preserves w d h (i:=2) (by rw [g];rfl)
  rw [g,play] at s q
  unfold period at u v
  split at s <;> split at q <;> first | contradiction | omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
