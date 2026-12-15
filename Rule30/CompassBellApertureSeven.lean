import Rule30.WatchMachine

/-!
A fixed fifteen-site wall with a seven-tick control period. When
the low bit of the growing word vanishes, seven true Rule 30 steps
replace the whole word and restore the same wall.
-/
namespace Rule30.Watched.Control.Seven

def trace (i : Nat) := ([126,42,75,13,9,73,108,55,5,113,92,23,16,31,65] : List Nat)[i]!
def wall (t : Nat) (i : Int) := (trace (i%15).toNat).testBit (t%7)
def clock (t : Nat) := decide (t%7≠0)

def state (t x : Nat) : Row := fun i =>
  if i≤0 then wall t i else x.testBit (i-1).toNat

def row (x : Nat) := state 0 x
def update (x : Nat) := Control.act 6 x

theorem left (t x : Nat) {i : Int} (h : i≤0) : state t x i=wall t i := if_pos h
theorem right (t x i : Nat) : state t x (1+↑i)=x.testBit i := by
  rw [state,if_neg (by omega),show ((1:Int)+↑i-1).toNat=i by omega]
theorem edge (t x : Nat) : state t x 1=x.testBit 0 := right t x 0
theorem center (t x : Nat) : state t x 0=clock t := by
  rw [left _ _ (by decide)]
  exact (show ∀ k : Fin 7,(126:Nat).testBit k.val=decide (k.val≠0) by decide)
    ⟨_,Nat.mod_lt _ (by decide)⟩

theorem behind (t : Nat) (i : Int) :
    localRule (wall t (i-1)) (wall t i) (wall t (i+1))=wall (t+1) i := by
  have a : ∀ k : Fin 15, ∀ u : Fin 7,
      localRule ((trace ((k.val+14)%15)).testBit u.val)
        ((trace k.val).testBit u.val) ((trace ((k.val+1)%15)).testBit u.val) =
      (trace k.val).testBit ((u.val+1)%7) := by decide +kernel
  have z := a ⟨(i%15).toNat,by omega⟩ ⟨t%7,by omega⟩
  simp only at z
  rw [show ((i%15).toNat+14)%15=((i-1)%15).toNat by omega,
    show ((i%15).toNat+1)%15=((i+1)%15).toNat by omega,
    show (t%7+1)%7=(t+1)%7 by omega] at z
  exact z

theorem one (t x : Nat) (safe : t%7=0 → x.testBit 0=false) :
    step (state t x)=state (t+1) (tick (clock t) x) := by
  funext i
  by_cases lt : i<0
  · rw [step,left _ _ (by omega),left _ _ (by omega),left _ _ (by omega),left _ _ (by omega),behind]
  by_cases e : i=0
  · subst i
    rw [step,left _ _ (by decide),center,show (0:Int)+1=1 by decide,edge,
      left _ _ (by decide),←behind,←left t x (i:=0) (by decide),center]
    by_cases h : t%7=0
    · rw [safe h,show wall t (0+1)=false by rw [wall,h];rfl]
    simp [localRule,clock,h]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [right,step,right,show (1:Int)+↑j+1=1+↑(j+1:Nat) by omega,right]
  cases j with
  | zero => rw [show (1:Int)+↑(0:Nat)-1=0 by decide,center,tick_zero]
  | succ j => rw [show (1:Int)+↑(j+1:Nat)-1=1+↑j by omega,right,tick_next]

theorem gate (x : Nat) : alarm.fires (row x) ↔ x.testBit 0=true := by
  rw [row,alarm_iff,center,edge]
  exact and_iff_right rfl

theorem pulse {x : Nat} (h : x.testBit 0=false) :
    Gap (row x) 7 (row (update x)) := by
  have path (k : Nat) (le : k≤7) : ∃ y, run (row x) k=state k y := by
    induction k with
    | zero => exact ⟨x,rfl⟩
    | succ k ih =>
      obtain ⟨y,d⟩ := ih (by omega)
      have z : k%7=0 → y.testBit 0=false := by
        intro g
        rw [show k=0 by omega,run] at d
        rw [←edge 0 y,←d,row,edge,h]
      exact ⟨_,by rw [run,d,one _ _ z]⟩
  constructor
  · rw [row,run,run,run,run,run,run,run,run,one _ _ (fun _ => h)]
    iterate 6 rw [one _ _ (by intro;omega)]
    funext i
    rfl
  intro j hj
  by_cases e : j=0
  · subst j;rw [run,gate,h];decide
  obtain ⟨y,d⟩ := path j (by omega)
  rw [d,alarm_iff,center,clock,decide_eq_true (show j%7≠0 by omega)]
  simp

theorem clipped (x n : Nat) : update x%2^n=update (x%2^(n+7))%2^n := by
  have m := initial x (n+7)
  exact Match.clip (((((((m.tick false).tick true).tick true).tick true).tick true).tick true).tick true)

end Rule30.Watched.Control.Seven
