import Rule30.TrackFlagSlateCapture

/-! The complete finite transition uses a fourteen-state detector,
a pending-read bit and the finite packet checker. Only a raw pair
of neighbors is supplied on a tick. -/
namespace Rule30.TrackFlag.Walk.Feed
open Rotor.Front.Pair.Compass
open Glide (P Starts)
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2200000

structure Receiver (p : CTS.Program) where
  front : Duo.Small.State
  pending : Bool
  pipe : Slate.Pipe p

def initial (p : CTS.Program) : Receiver p :=
  ⟨.idle none,false,Slate.ready (Slate.init p)⟩

def sample (v : Bool) (s : Slate.Pipe p) (u : Duo.Sight) :=
  if v then Slate.feed s u.1 else (s,false)

def transition (r : Receiver p) (u : Duo.Sight) : Receiver p × Bool :=
  let v := sample r.pending r.pipe u
  (⟨Duo.Small.next r.front u,Duo.Small.emit r.front u,v.1⟩,v.2)

def state (p : CTS.Program) (f : Nat → Duo.Sight) : Nat → Receiver p
  | 0 => initial p
  | t+1 => (transition (state p f t) (f t)).1

def hit (p : CTS.Program) (f : Nat → Duo.Sight) (t : Nat) :=
  (transition (state p f t) (f t)).2

def input (q : Nat) (x : Row) (t : Nat) : Duo.Sight :=
  (run x t (address q t),run x t (address q t+1))

theorem paired (p : CTS.Program) (f : Nat → Duo.Sight) (t : Nat) :
    (state p f t).front=Duo.Small.state f t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [state,transition,ih,Duo.Small.state]

theorem delayed (p : CTS.Program) (f : Nat → Duo.Sight) (t : Nat) :
    (state p f (t+1)).pending=Duo.Small.hit f t := by
  simp only [state,transition,paired,Duo.Small.hit]

theorem sensors (p : CTS.Program) (f : Nat → Duo.Sight) (t : Nat) :
    ((state p f (t+1)).pipe,hit p f t)=
    sample (state p f t).pending (state p f t).pipe (f t) := by
  rw [state,hit,transition]

variable {p : CTS.Program} {w : Word} {e t : Nat}

theorem wants (a : Starts p) (w : Word) (t : Nat) :
    (state p (view p ((Queue.code p).row w)) t).pending=true ↔
    ∃e,Slate.matchAt (P p) w e ∧ t=finish p e+2 := by
  cases t with
  | zero =>
    constructor
    · intro h;contradiction
    rintro ⟨i,_,d⟩
    omega
  | succ t =>
    rw [delayed]
    cases t with
    | zero =>
      constructor
      · intro h;contradiction
      rintro ⟨i,_,d⟩
      omega
    | succ t =>
      rw [captured a]
      constructor
      · rintro ⟨i,g,d⟩
        exact ⟨i,g,by omega⟩
      rintro ⟨i,g,d⟩
      exact ⟨i,g,by omega⟩

theorem appointed (p : CTS.Program) (e : Nat) : epoch p (finish p e+2)=e :=
  inside (by unfold finish;omega) (by omega)

theorem localStep (a : Starts p) (w : Word) (t : Nat) :
    let f := view p ((Queue.code p).row w)
    let s := (state p f t).pipe
    let e := epoch p t
    ((state p f (t+1)).pipe,hit p f t)=
    if t=finish p e+2 then Slate.send (P p) w e s else (s,false) := by
  let f := view p ((Queue.code p).row w)
  dsimp only
  rw [sensors,sample]
  by_cases h : (state p f t).pending=true
  · obtain ⟨i,b,rfl⟩ := (wants a w t).mp h
    rw [if_pos h,appointed,if_pos rfl,Slate.send,if_pos b,payload b.1 b.2]
  rw [if_neg h]
  split
  · rename_i y
    have g : ¬Slate.matchAt (P p) w (epoch p t) :=
      fun k => h ((wants a w t).mpr ⟨_,k,y⟩)
    rw [Slate.send,if_neg g]
  rfl

end Rule30.TrackFlag.Walk.Feed
