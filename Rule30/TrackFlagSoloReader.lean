import Rule30.TrackFlagSoloClock

/-! One raw cell per ordinary tick. A 39-state front detector
and three delay bits drive a packet receiver. Neither the front
nor the packet control is told about the path or the clock. -/
namespace Rule30.TrackPairRead.Solo
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Single (Begins)
open TrackFlag.Walk (epoch)
open TrackFlag.Walk.Feed (date)
open TrackFlag.Slate.Registers (Buffer fresh push)
set_option Elab.async false
set_option maxHeartbeats 2200000

structure State (p : CTS.Program) where
  front : Single.Reader.State
  first : Bool
  second : Bool
  third : Bool
  buffer : Buffer p

def initial (p : CTS.Program) : State p := ⟨.cold 0,false,false,false,fresh p⟩

def sample (v : Bool) (s : Buffer p) (u : Bool) := if v then push s u else (s,false)

def transition (s : State p) (b : Bool) : State p × Bool :=
  let r := Single.Reader.transition s.front b
  let d := sample s.third s.buffer b
  (⟨r.1,r.2,s.first,s.second,d.1⟩,d.2)

def state (p : CTS.Program) (f : Nat → Bool) : Nat → State p
  | 0 => initial p
  | t+1 => (transition (state p f t) (f t)).1

def hit (p : CTS.Program) (f : Nat → Bool) (t : Nat) :=
  (transition (state p f t) (f t)).2

def input (b : Nat) (x : Row) (t : Nat) := run x t (address b t)

theorem paired (p : CTS.Program) (f : Nat → Bool) (t : Nat) :
    (state p f t).front=Single.Reader.state f t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [state,transition,ih,Single.Reader.state]

theorem delayed (p : CTS.Program) (f : Nat → Bool) (t : Nat) :
    (state p f (t+3)).third=Single.Reader.hit f t := by
  change (state p f (t+1+1+1)).third=_
  simp only [state,transition,paired,Single.Reader.hit]

theorem sensors (p : CTS.Program) (f : Nat → Bool) (t : Nat) :
    ((state p f (t+1)).buffer,hit p f t)=
    sample (state p f t).third (state p f t).buffer (f t) := by
  rw [state,hit,transition]

variable {p : CTS.Program}

theorem wants (a : Begins p) (w : Word) (t : Nat) :
    (state p (view p ((Queue.code p).row w)) t).third=true ↔
    ∃e,good p w e ∧ t=finish p e+6 := by
  by_cases h : 3≤t
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm 3 u,delayed,detected a]
    constructor
    · rintro ⟨e,g,l⟩
      exact ⟨e,g,by omega⟩
    rintro ⟨e,g,l⟩
    exact ⟨e,g,by omega⟩
  constructor
  · intro y
    have z : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases z with rfl|rfl|rfl <;> contradiction
  rintro ⟨e,_,z⟩
  omega

theorem appointed (p : CTS.Program) (e : Nat) : epoch p (finish p e+6)=e :=
  during (by unfold finish;omega) (by omega)

theorem localStep (a : Begins p) (w : Word) (t : Nat) :
    let f := view p ((Queue.code p).row w)
    let s := (state p f t).buffer
    let e := epoch p t
    ((state p f (t+1)).buffer,hit p f t)=
    if t=finish p e+6 then send p w e s else (s,false) := by
  let f := view p ((Queue.code p).row w)
  dsimp only
  rw [sensors,sample]
  by_cases h : (state p f t).third=true
  · obtain ⟨i,b,rfl⟩ := (wants a w t).mp h
    rw [if_pos h,appointed,if_pos rfl,send,if_pos b,payload a b.1 b.2.1]
  rw [if_neg h]
  split
  · rename_i y
    have g : ¬good p w (epoch p t) := fun k => h ((wants a w t).mpr ⟨_,k,y⟩)
    rw [send,if_neg g]
  rfl

end Rule30.TrackPairRead.Solo
