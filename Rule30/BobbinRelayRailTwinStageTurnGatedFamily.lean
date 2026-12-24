import Rule30.BobbinRelayRailTwinStageTurnGatedStart

/-!
Changing one d operand after k increments selects a countdown to the
first low or growth forever on the same periodic command tail.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Family
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 8000000

/-- Increase for k visits. The next d-pair of the initial row chooses
whether the stream of 11 records keeps adding or keeps subtracting. -/
def program (k : Nat) (stop : Bool) : Program := fun j =>
  if j<k then ⟨false,true⟩ else if j=k then ⟨false,!stop⟩ else ⟨true,true⟩

theorem later (k : Nat) (stop : Bool) (j : Nat) (h : k<j) :
    program k stop j=⟨true,true⟩ := by
  rw [program,if_neg (by omega),if_neg (by omega)]

theorem eval (stop : Bool) (k j : Nat) :
    stateAt ⟨0,false⟩ (program k stop) j=
    if k<j ∧ stop=true then ⟨2*k+1-j,true⟩ else ⟨j,false⟩ := by
  induction j with
  | zero => rw [if_neg (by omega)];rfl
  | succ j ih =>
    rw [stateAt,ih]
    by_cases l : j<k
    · rw [if_neg (show ¬(k<j+1 ∧ stop=true) by omega),
        if_neg (show ¬(k<j ∧ stop=true) by omega),program,if_pos l]
      rfl
    by_cases e : j=k
    · subst j
      rw [program,if_neg l,if_pos rfl,if_neg (show ¬(k<k ∧ stop=true) by omega),
        show 2*k+1-(k+1)=k by omega]
      cases stop <;> simp [Value.next,Value.last,Value.first,Value.credit,Bool.toNat]
    rw [later _ _ _ (by omega)]
    cases stop
    · rw [if_neg (by simp),if_neg (by simp)]
      rfl
    rw [if_pos (by exact ⟨by omega,rfl⟩),if_pos (by exact ⟨by omega,rfl⟩)]
    rw [show 2*k+1-(j+1)=2*k+1-j-1 by omega]
    rfl

theorem fails (stop : Bool) (k j : Nat) :
    ¬(stateAt ⟨0,false⟩ (program k stop) j).enabled (program k stop j) ↔
      stop=true ∧ 2*k+1≤j := by
  rw [Value.bad,eval]
  by_cases h : k<j
  · rw [later _ _ _ h]
    cases stop <;> simp [h] <;> omega
  · rw [if_neg (by omega)]
    simp
    omega

theorem valid (stop : Bool) (k j : Nat) :
    Legal ⟨0,false⟩ (program k stop) j ↔ stop=false ∨ j≤2*k+1 := by
  constructor
  · intro h
    cases stop
    · exact .inl rfl
    right
    exact Nat.le_of_not_gt (fun g => (fails true k _).mpr ⟨rfl,(Nat.le_refl _)⟩ (h (2*k+1) g))
  intro h u l
  apply Classical.byContradiction
  intro e
  obtain ⟨p,v⟩ := (fails _ _ _).mp e
  rw [p] at h
  rcases h with h|h
  · contradiction
  omega

theorem countdown (k : Nat) :
    (∀j<2*k+1,signal false (program k true) j=true) ∧
    signal false (program k true) (2*k+1)=false :=
  (first _ _ _).mpr ⟨(valid _ _ _).mpr (.inr (Nat.le_refl _)),(fails _ _ _).mpr ⟨rfl,(Nat.le_refl _)⟩⟩

theorem growing (k j : Nat) :
    signal false (program k false) j=true ∧
    Seen (input false (program k false)) (4+1365*j) (22+1958*j) ⟨j,false⟩ := by
  have h (u) := (valid false k u).mpr (.inl rfl)
  refine ⟨(infinite _ _).mpr h j,?_⟩
  have g := physical (h j)
  rw [eval,if_neg (by simp)] at g
  exact g

theorem remaining (k j : Nat) (l : j≤k) :
    let r := k+1+j
    Seen (input false (program k true)) (4+1365*r) (22+1958*r) ⟨k-j,true⟩ := by
  have g := physical ((valid true k (k+1+j)).mpr (.inr (by omega)))
  rw [eval,if_pos ⟨by omega,rfl⟩,show 2*k+1-(k+1+j)=k-j by omega] at g
  exact g

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Family
