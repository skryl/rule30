import Rule30.WatchRetention

/-!
A third background. The twelve left cells repeat every three ticks
and feed 011 to the word at site 1. The same fixed 01 detector
stays active at every intermediate tick.
-/
namespace Rule30.Watched.Control.Twelve

def trace : Nat → Nat
  | 0 => 6 | 1 => 4 | 2 => 4 | 3 => 6
  | 4 => 3 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 5 | 9 => 1 | 10 => 1 | _ => 5

def wall (t : Nat) (i : Int) := (trace (i%12).toNat).testBit (t%3)
def clock (t : Nat) := decide (t%3≠0)
def state (t x : Nat) : Row := fun i =>
  if i≤0 then wall t i else x.testBit (i-1).toNat

theorem left (t x : Nat) {i : Int} (h : i≤0) : state t x i=wall t i := if_pos h
theorem right (t x i : Nat) : state t x (1+↑i)=x.testBit i := by
  rw [state,if_neg (by omega),show ((1:Int)+↑i-1).toNat=i by omega]
theorem edge (t x : Nat) : state t x 1=x.testBit 0 := right t x 0
theorem center (t x : Nat) : state t x 0=clock t := by
  rw [left _ _ (by decide)]
  exact (show ∀ k : Fin 3,(6:Nat).testBit k.val=decide (k.val≠0) by decide)
    ⟨_,Nat.mod_lt _ (by decide)⟩

private theorem behind (t : Nat) (i : Int) :
    localRule (wall t (i-1)) (wall t i) (wall t (i+1))=wall (t+1) i := by
  have a : ∀ k : Fin 12, ∀ u : Fin 3,
      localRule ((trace ((k.val+11)%12)).testBit u.val)
        ((trace k.val).testBit u.val) ((trace ((k.val+1)%12)).testBit u.val) =
      (trace k.val).testBit ((u.val+1)%3) := by decide +kernel
  have z := a ⟨(i%12).toNat,by omega⟩ ⟨t%3,by omega⟩
  simp only at z
  rw [show ((i%12).toNat+11)%12=((i-1)%12).toNat by omega,
    show ((i%12).toNat+1)%12=((i+1)%12).toNat by omega,
    show (t%3+1)%3=(t+1)%3 by omega] at z
  exact z

theorem one (t x : Nat) (safe : t%3=0 → x.testBit 0=false) :
    step (state t x)=state (t+1) (tick (clock t) x) := by
  funext i
  by_cases lt : i<0
  · rw [step,left _ _ (by omega),left _ _ (by omega),left _ _ (by omega),left _ _ (by omega),behind]
  by_cases e : i=0
  · subst i
    rw [step,left _ _ (by decide),center,show (0:Int)+1=1 by decide,edge,
      left _ _ (by decide),←behind,←left t x (i:=0) (by decide),center]
    by_cases h : t%3=0
    · rw [safe h,show wall t (0+1)=false by rw [wall,h];rfl]
    simp [localRule,clock,h]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [right,step,right,show (1:Int)+↑j+1=1+↑(j+1:Nat) by omega,right]
  cases j with
  | zero => rw [show (1:Int)+↑(0:Nat)-1=0 by decide,center,tick_zero]
  | succ j => rw [show (1:Int)+↑(j+1:Nat)-1=1+↑j by omega,right,tick_next]

theorem gate (x : Nat) : alarm.fires (state 0 x) ↔ x.testBit 0=true := by
  rw [alarm_iff,center,edge]
  exact and_iff_right rfl

theorem pulse {x : Nat} (e : x.testBit 0=false) :
    Gap (state 0 x) 3 (state 0 (act 2 x)) := by
  constructor
  · rw [run,run,run,run,one _ _ (fun _ => e),one _ _ (by intro h;omega),
      one _ _ (by intro h;omega)]
    funext i
    rfl
  intro j hj
  rw [alarm_iff]
  match j with
  | 0 => rw [run,edge,e];simp
  | 1 => rw [run,run,one _ _ (fun _ => e),center];simp [clock]
  | 2 =>
    rw [run,run,run,one _ _ (fun _ => e),one _ _ (by intro h;omega),center]
    simp [clock]
  | _+3 => omega

end Rule30.Watched.Control.Twelve
