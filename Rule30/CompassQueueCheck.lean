import Rule30.CompassQueueConfirm

/-!
A total Boolean check of each proposed command interval.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue
open CTS (Program Config)

def eventAt (size d : Nat) (x : Row) (done : Bool) (t : Nat) : Bool :=
  let q := board d x
  if done then someUpTo t fun j => q.popAt x j none t else
    someUpTo t fun j => someBit fun b => someUpTo t fun a =>
      q.popAt x j (some b) a &&
      q.extendAt (q.after x a) (if b then read size d x j else 0) (t-a)

theorem checked {p : Program} {c : Config p} {x : Row} (h : State c x) (b : Bool) (t : Nat) :
    eventAt p.size (data p).length x b t=true ↔ Event p.size (data p).length x b t := by
  obtain ⟨j,_,rfl⟩ := h
  let q := panel p
  rw [eventAt,Event,(hardware ..).1]
  split
  · simp only [anyBound,Panel.readPop]
    constructor
    · rintro ⟨i,_,g⟩
      exact ⟨i,g⟩
    rintro ⟨i,g⟩
    exact ⟨i,Nat.le_of_lt (q.popBound g),g⟩
  simp only [anyBound,anyBit,Bool.and_eq_true,Panel.readPop]
  constructor
  · rintro ⟨i,_,v,a,u,g,r⟩
    obtain ⟨w,e⟩ := q.surviving g
    rw [install,e,Panel.confirmed] at r
    exact ⟨i,v,a,t-a,g,by rw [install,e];exact r,by omega⟩
  rintro ⟨i,v,a,e,g,r,rfl⟩
  have := q.popBound g
  obtain ⟨w,z⟩ := q.surviving g
  refine ⟨i,by omega,v,a,by omega,g,?_⟩
  rw [install,z,Panel.confirmed,Nat.add_sub_cancel_left]
  rwa [←z]

theorem clockTicks (d : Nat) (x : Row) (t : Nat) : ticks d x t=Tally.period d*2^4*t := by
  change Tally.period (Tally.stored d 1 x).length*2^4*t=_
  simp [Tally.stored]

theorem minimum (d : Nat) (x : Row) (t : Nat) : t≤ticks d x t :=
  Nat.le_mul_of_pos_left _ ((board d x).e.positive (board d x).i)

end Rule30.Rotor.Front.Pair.Compass.Queue
