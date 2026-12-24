import Rule30.BobbinRelayRailTwinStageTurnGatedRearWest

/-!
Use the physical rear predicate once. A 10 command subtracts one
exactly in the nonzero branch. Keep that count readable forever with
00 or spend it on 11. With 11 from the start the rear selects between
indefinite growth and a countdown without any written branch code.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Rear
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 18000000

def direction := repeatCode ⟨true,true⟩
def conditional (hold : Bool) : Program
  | 0 => ⟨true,false⟩
  | _+1 => if hold then ⟨false,false⟩ else ⟨true,true⟩

def cost (j : Nat) := (j != 0).toNat

variable {x : Tape} {n i j k : Nat} {a : Bool}

theorem evaluate (i j k : Nat) :
    stateAt (value i j) direction k=⟨if j=0 then i+k else i-k,j != 0⟩ := by
  induction k with
  | zero => simp [value,stateAt]
  | succ k ih =>
    rw [stateAt,ih]
    cases j
    · rw [if_pos rfl,if_pos rfl];rfl
    rw [if_neg (by omega),if_neg (by omega),show i-(k+1)=i-k-1 by omega]
    rfl

theorem validity (i j k : Nat) :
    Legal (value i j) direction k ↔ j=0 ∨ k≤i := by
  constructor
  · intro l
    by_cases h : j=0
    · exact .inl h
    right
    apply Classical.byContradiction
    intro h'
    have e := l i (by omega)
    apply (Value.bad _ _).mpr _ e
    rw [evaluate]
    simp [h,direction,repeatCode]
  intro h u l
  apply Classical.byContradiction
  intro b
  have r := (Value.bad _ _).mp b
  simp [evaluate] at r
  rw [if_neg r.2.1] at r
  omega

theorem modified (hold : Bool) (i j k : Nat) :
    stateAt (value i j) (conditional hold) (k+1)=
      ⟨i-cost j-(if hold then 0 else k),true⟩ := by
  induction k with
  | zero =>
    rw [stateAt,stateAt,conditional]
    exact (Value.table i (j != 0)).2.2.1.trans (by cases hold <;> rfl)
  | succ k ih =>
    rw [stateAt,ih,conditional]
    cases hold
    · rw [if_neg (by decide),if_neg (by decide),if_neg (by decide),
        show i-cost j-(k+1)=i-cost j-k-1 by omega]
      rfl
    rfl

theorem validConditional (i j k : Nat) :
    Legal (value i j) (conditional false) k ↔ k+cost j≤i+1 := by
  have bad (r : Nat) : ¬(stateAt (value i j) (conditional false) r).enabled
      (conditional false r) ↔ i+1≤r+cost j := by
    rw [Value.bad]
    cases r with
    | zero => cases j <;> simp [value,cost,stateAt,conditional] <;> omega
    | succ r => simp [modified,conditional] <;> omega
  have b : cost j≤1 := by cases j <;> simp [cost]
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro v
    exact (bad (i+1-cost j)).mpr (by omega) (h _ (by omega))
  intro h r v
  apply Classical.byContradiction
  intro e
  have := (bad r).mp e
  omega

namespace Loaded

theorem switch (p : Loaded x n i j a (stock direction 0)) :
    ((∀r<k,test (config x n) r=true) ∧ test (config x n) k=false) ↔
    j≠0 ∧ k=i := by
  rw [p.first,validity,Value.bad]
  rw [evaluate]
  cases j <;> simp [direction,repeatCode] <;> omega

theorem moving (p : Loaded x n i j a (stock direction 0)) (h : j=0 ∨ k≤i) :
    Seen x (354+1365*k) (n+467+1958*k) ⟨if j=0 then i+k else i-k,j != 0⟩ := by
  rw [←evaluate]
  exact p.read ((validity _ _ _).mpr h)

theorem countDown (p : Loaded x n i j a (stock (conditional false) 0)) :
    ((∀r<k,test (config x n) r=true) ∧ test (config x n) k=false) ↔
    k+cost j=i+1 := by
  rw [p.first,validConditional]
  have e := validConditional i j (k+1)
  have u : Legal (value i j) (conditional false) (k+1) ↔
      Legal (value i j) (conditional false) k ∧
        (stateAt (value i j) (conditional false) k).enabled (conditional false k) := by
    constructor
    · exact fun l => ⟨fun r h => l r (by omega),l _ (by omega)⟩
    rintro ⟨h,g⟩ r l
    by_cases b : r=k
    · subst r;exact g
    exact h r (by omega)
  rw [u,validConditional] at e
  constructor
  · rintro ⟨h,b⟩
    have v : ¬k+1+cost j≤i+1 := fun v => b (e.mpr v).2
    omega
  intro h
  exact ⟨by omega,fun v => by have := e.mp ⟨by omega,v⟩;omega⟩

theorem retain (p : Loaded x n i j a (stock (conditional true) 0)) (l : cost j≤i) (k : Nat) :
    test (config x n) k=true ∧
    Seen x (354+1365*(k+1)) (n+467+1958*(k+1)) ⟨i-cost j,true⟩ := by
  have h : Legal (value i j) (conditional true) (k+1) := by
    intro r _
    apply Classical.byContradiction
    intro v
    have b := (Value.bad _ _).mp v
    cases r with
    | zero => cases j <;> simp [value,cost,stateAt] at l b <;> omega
    | succ r => simp [conditional] at b
  refine ⟨p.legal.mp h k (by omega),?_⟩
  have r := p.read h
  rw [modified] at r
  exact r

end Loaded

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Rear
