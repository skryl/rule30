import Rule30.CompassQueueFlareDriftGridSwap

/-! Count down through all commands, including the regeneration and the last zero. There is no restriction on the number of ordinary pairs on either side. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Bell.Crest.Scan.Relay (Contact)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {b : Bool}

open Scan (aphase zeros pairs turn turn_even turn_step pairs_end zeros_end spin Next high_one high_zero source)
open Duet (Cfg)

theorem advance (m q : Nat) (h : q<7*m+3) : Next (short m (q+1)) (short m q) := by
  by_cases u : q<m
  · rw [short,short,if_pos (by omega),if_pos (by omega),aphase,aphase,zeros]
    by_cases e : (m+1+q)%2=0
    · rw [if_neg (by omega),if_pos e];exact ⟨(by intro g;cases g),high_zero _⟩
    rw [if_pos (by omega),if_neg e];exact ⟨(by intro g; cases g),rfl⟩
  by_cases u' : q<3*m
  · rw [shrinking (by omega) (by omega),shrinking (by omega) (by omega),
      show q+1-m=q-m+1 by omega]
    exact shrink_step m _ (by omega)
  by_cases a : q=3*m
  · rw [a,generated (by omega) (by omega),Nat.sub_self,
      shrinking (by omega) (by omega),show 3*m-m=2*m by omega,shrink_end]
    exact ⟨(by intro g;cases g),rfl⟩
  by_cases d : q<5*m+1
  · rw [generated (by omega) (by omega),generated (by omega) (by omega),
      show q+1-(3*m+1)=q-(3*m+1)+1 by omega]
    exact turn_step m _ _ (by omega)
  by_cases e : q=5*m+1
  · rw [generated (q:=q) (by omega) (by omega),show q-(3*m+1)=2*m by omega,turn_even,
      Nat.sub_self,pairs,List.append_nil,short,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_pos (by omega)]
    exact ⟨(by intro g;cases g),high_zero _⟩
  by_cases f : q=5*m+2
  · rw [original (by omega),show q+1-(5*m+3)=0 by omega,short,if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_pos f]
    exact ⟨(by intro g;cases g),rfl⟩
  rw [original (by omega),original (by omega),
      show q+1-(5*m+3)=q-(5*m+3)+1 by omega]
  exact turn_step m _ _ (by omega)

theorem calculated (l : i≤m) (e : j≤span m i) :
    Scan.source (data m i) j=short m (span m i-j) := by
  induction j with
  | zero => exact (start _ _).symm
  | succ j ih =>
    have z := advance m (span m i-(j+1)) (by unfold span;omega)
    rw [show span m i-(j+1)+1=span m i-j by omega] at z
    rw [Scan.source,Duet.advance,←Scan.source,ih (by omega),z.2]

theorem exhaustion (l : i≤m) :
    First (fun j => CTS.halted (Scan.source (data m i) j)) (span m i) := by
  constructor
  · dsimp only;rw [calculated l (Nat.le_refl _),Nat.sub_self];exact finished _
  intro j h
  dsimp only
  rw [calculated l (by omega : j≤span m i),show span m i-j=span m i-(j+1)+1 by omega]
  exact (advance m _ (by unfold span;omega)).1

theorem returns (l : i≤m) :
    Scan.source (data m i) (2*m+2)=Scan.low (pairs i ++ [false] ++ pairs (m-i)) ∧
    Scan.source (data m i) (2*m+2+2*i)=Scan.low (false::pairs m) ∧
    Scan.source (data m i) (2*m+3+2*i)=Scan.high (pairs m) := by
  rw [calculated l (by unfold span;omega),calculated l (by unfold span;omega),
    calculated l (by unfold span;omega),show span m i-(2*m+3+2*i)=3*m by unfold span;omega,
    generated (by unfold span;omega) (by unfold span;omega),
    generated (by unfold span;omega) (by unfold span;omega),
    show span m i-(2*m+2)-(3*m+1)=2*i by unfold span;omega,
    show span m i-(2*m+2+2*i)-(3*m+1)=0 by unfold span;omega,turn_even,List.append_assoc,
    shrinking (by omega) (by omega),show 3*m-m=2*m by omega,shrink_end]
  exact ⟨rfl,rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
