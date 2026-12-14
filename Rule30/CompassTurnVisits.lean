import Rule30.CompassTurnFence

/-!
All trajectories reach arbitrarily high commands taking each arm.
The three named visits use only the common orbit from a given input.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Turn
open Gray (index state)

def top (j : Nat) := 2^j-1
def near (j : Nat) := 15*2^j-1
def previous (j : Nat) := 14*2^j-1

theorem crest (j : Nat) :
    j=index (top j) ∧ branch (top j) j=true ∧ step (top j)=3*2^j ∧
      target (top j)=j+1 := by
  have e : top j+1=2^j*(2*0+1) := by rw [top,Nat.sub_add_cancel (Nat.two_pow_pos _),Nat.mul_one]
  obtain ⟨a,b⟩ := address e
  have c : branch (top j) j=true := b
  refine ⟨a,c,?_,?_⟩
  · rw [step,trial,←a,c,e,Nat.pow_succ];simp;omega
  rw [target,←a,c];rfl

theorem close (j : Nat) :
    j=index (near j) ∧ branch (near j) j=false ∧ step (near j)=15*2^j ∧
      target (near j)=j := by
  have p := Nat.two_pow_pos j
  have e : near j+1=2^j*(2*7+1) := by unfold near;omega
  obtain ⟨a,b⟩ := address e
  have c : branch (near j) j=false := b
  refine ⟨a,c,?_,?_⟩
  · rw [step,trial,←a,c,e];simp;omega
  rw [target,←a,c];rfl

theorem previousStep (j : Nat) : step (previous j)=14*2^j := by
  have p := Nat.two_pow_pos j
  have e : previous j+1=2^(j+1)*(2*3+1) := by rw [previous,Nat.pow_succ];omega
  obtain ⟨a,b⟩ := address e
  have c : branch (previous j) (j+1)=false := b
  rw [step,trial,←a,c,e,Nat.pow_succ];simp;omega

theorem cycle (j : Nat) : Hit (top j) (top (j+2)) := by
  have p := Nat.two_pow_pos j
  apply (once (top j)).thenHit
  rw [(crest j).2.2.1,top,Nat.pow_add,Nat.mul_comm 3]
  exact attain (m:=3) (by decide) (Nat.le_refl _) (by omega)

theorem paths (j : Nat) :
    Hit (top (j+2)) (near j) ∧ Hit (near j) (top (j+4)) := by
  have p := Nat.two_pow_pos j
  constructor
  · have a : Hit (step (top (j+2))) (previous j) := by
      rw [(crest (j+2)).2.2.1,previous,
        show 14*2^j=2^(j+1)*(6+1) by rw [Nat.pow_succ];omega]
      apply attain (by decide)
      · rw [Nat.pow_add 2 j 2,Nat.pow_succ];omega
      rw [Nat.pow_add 2 j 2,Nat.pow_succ];omega
    apply ((once _).thenHit a).thenHit
    apply (once _).thenHit
    rw [previousStep,near,Nat.mul_comm 15]
    exact attain (m:=14) (by decide) (by omega) (by omega)
  apply (once _).thenHit
  rw [(close j).2.2.1,top,Nat.pow_add]
  exact attain (m:=15) (by decide) (by omega) (by omega)

theorem cross {n k : Nat} (h : n<2^(k+1)) (g : 2^(k+1)≤step n) :
    n=top (k+1) ∨ n=top k := by
  by_cases u : n+1=2^(k+1)
  · left;rw [top,←u];omega
  obtain ⟨m,e⟩ := Gray.boundary n
  let j := index n
  have p := Nat.two_pow_pos j
  have f := Nat.le_of_dvd (show 0<n+1 by omega) (show 2^j ∣ n+1 from ⟨_,e⟩)
  have l : j≤k := by
    by_cases z : k+1≤j
    · have := Nat.le_of_dvd p (Nat.pow_dvd_pow 2 z)
      omega
    omega
  have b : branch n j=true := by
    by_cases v : branch n j=false
    · have s : step n=n+1 := by rw [step,show index n=j by rfl,v];exact (trials ..).1
      omega
    simpa using v
  have a : m%4=0 := of_decide_eq_true ((address e).2.symm.trans b)
  change n+1=2^j*(2*m+1) at e
  have z : step n=2^j*(2*m+3) := by
    rw [step,trial,show index n=j from rfl,b,e,Nat.pow_succ,show 2*m+3=2*m+1+2 by omega,
      Nat.mul_add (2^j) (2*m+1)];simp
  by_cases eq : j=k
  · right
    rw [top,←eq]
    have d : 2^j*(2*m+1)<2^j*2 := by rw [←e,eq,←Nat.pow_succ];omega
    have := Nat.lt_of_mul_lt_mul_left d
    rw [show m=0 by omega,Nat.mul_one] at e
    change n+1=2^j at e
    omega
  obtain ⟨r,w⟩ := Nat.pow_dvd_pow 2 (show j+2≤k+1 by omega)
  rw [Nat.pow_add 2 j 2,Nat.mul_assoc] at w
  have s : 2^j*(2*m+1)<2^j*(4*r) := by
    rw [←show 2^(k+1)=2^j*(4*r) from w,←show n+1=2^j*(2*m+1) from e]
    omega
  have y := Nat.lt_of_mul_lt_mul_left s
  rw [z,w] at g
  have m' := Nat.le_of_mul_le_mul_left g p
  change 4*r≤2*m+3 at m'
  omega

theorem reach {k n : Nat} (h : n<2^(k+1)) : Hit n (top k) ∨ Hit n (top (k+1)) := by
  by_cases g : 2^(k+1)≤step n
  · rcases cross h g with e|e
    · right;exact ⟨0,e⟩
    left;exact ⟨0,e⟩
  have u := progress n
  rcases reach (show step n<2^(k+1) by omega) with a|a
  · left;exact (once _).thenHit a
  right;exact (once _).thenHit a
termination_by 2^(k+1)-n
decreasing_by omega

end Rule30.Rotor.Front.Pair.Compass.Turn
