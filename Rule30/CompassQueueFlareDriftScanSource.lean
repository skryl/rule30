import Rule30.CompassQueueFlareDriftScan

/-! A single misplaced one in a tape of pairs causes a phase slip. The station index q labels the actual residual tape throughout all passes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Duet (Word Cfg)

def span (m i : Nat) := 5*m+6+2*i
def last (m : Nat) := 7*m+6
def data (m i : Nat) := pairs i ++ ([true,true] ++ pairs (m-i))

def state (m q : Nat) : Cfg :=
  if q≤m+1 then aphase (m+q) (zeros q) else
  if q≤3*m+1 then thin m (q-(m+1)) else
  if q=3*m+2 then low (true::pairs m) else
  if q=3*m+3 then high (false::true::pairs m) else
  if q≤5*m+4 then turn m [false,false,true] (q-(3*m+4)) else
  if q=5*m+5 then high (true::(pairs m ++ [false])) else
  turn m [true,true] (q-(5*m+6))

theorem state_thin {m q : Nat} (l : m+1≤q) (u : q≤3*m+1) :
    state m q=thin m (q-(m+1)) := by
  rw [state]
  split
  · rw [show q=m+1 by omega,Nat.sub_self,aphase,if_neg (by omega)]
    rfl
  rfl

theorem state_turn {m q : Nat} (l : 3*m+4≤q) (u : q≤5*m+4) :
    state m q=turn m [false,false,true] (q-(3*m+4)) := by
  rw [state,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos u]

theorem state_input {m q : Nat} (l : 5*m+6≤q) :
    state m q=turn m [true,true] (q-(5*m+6)) := by
  rw [state,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega)]

theorem turn_even {m i : Nat} (w : Word) :
    turn m w (2*i)=low (pairs i ++ (w ++ pairs (m-i))) := by
  rw [turn,aphase,if_pos (by omega),spin,if_pos (by omega),
    show 2*i/2=i by omega,show (2*i+1)/2=i by omega]

theorem thin_even (m : Nat) : thin m (2*m)=high (pairs m ++ [false]) := by
  rw [thin,aphase,if_neg (by omega),spin,if_pos (by omega),
    show 2*m/2=m by omega,show m+1-(2*m+1)/2=1 by omega]
  rfl

theorem initial (m i : Nat) : state m (span m i)=CTS.initial Duet.table (data m i) := by
  rw [state_input (by unfold span;omega),span,Nat.add_sub_cancel_left,turn_even]
  rfl

theorem terminal (m : Nat) : CTS.halted (state m 0) := by
  rw [state,if_pos (by omega),aphase]
  split <;> rfl

theorem zero_step (m q : Nat) (h : q<m+1) : Next (state m (q+1)) (state m q) := by
  rw [state,state,if_pos (by omega),if_pos (by omega),aphase,aphase,zeros]
  by_cases e : (m+q)%2=0
  · rw [if_neg (by omega),if_pos e];exact ⟨(by intro g;cases g),high_zero _⟩
  rw [if_pos (by omega),if_neg e];exact ⟨(by intro g;cases g),rfl⟩

set_option maxHeartbeats 500000 in
theorem state_step (m q : Nat) (h : q<last m) : Next (state m (q+1)) (state m q) := by
  unfold last at h
  by_cases l : q<m+1
  · exact zero_step m q l
  by_cases u : q<3*m+1
  · rw [state_thin (by omega) (by omega),state_thin (by omega) (by omega),
      show q+1-(m+1)=q-(m+1)+1 by omega]
    exact thin_step m _ (by omega)
  by_cases a : q=3*m+1
  · rw [state_thin (q:=q) (by omega) (by omega),show q-(m+1)=2*m by omega,
      thin_even,state,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    exact ⟨(by intro g;cases g),rfl⟩
  by_cases b : q=3*m+2
  · rw [state,state,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
      if_neg (by omega),if_neg (by omega),if_pos b]
    exact ⟨(by intro g;cases g),high_zero _⟩
  by_cases c : q=3*m+3
  · rw [state_turn (by omega) (by omega),show q+1-(3*m+4)=0 by omega,
      state,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos c]
    exact ⟨(by intro g;cases g),rfl⟩
  by_cases d : q<5*m+4
  · rw [state_turn (by omega) (by omega),state_turn (by omega) (by omega),
      show q+1-(3*m+4)=q-(3*m+4)+1 by omega]
    exact turn_step m _ _ (by omega)
  by_cases e : q=5*m+4
  · rw [state_turn (q:=q) (by omega) (by omega),show q-(3*m+4)=2*m by omega,turn_even,
      Nat.sub_self,pairs,List.append_nil,state,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    refine ⟨(by intro g;cases g),?_⟩
    rw [high_one,List.append_assoc]
    rfl
  by_cases f : q=5*m+5
  · rw [state_input (by omega),show q+1-(5*m+6)=0 by omega,state,if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos f]
    exact ⟨(by intro g;cases g),rfl⟩
  rw [state_input (by omega),state_input (by omega),
      show q+1-(5*m+6)=q-(5*m+6)+1 by omega]
  exact turn_step m _ _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan
