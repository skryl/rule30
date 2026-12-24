import Rule30.BobbinLogicTailPrimeEpochSwitchScanSeven

/-! An infinite chain of data-dependent writes on two fixed finite
patches. Consecutive prefixes of the causal path agree exactly. -/

namespace Rule30.WriteChain.Scan.Relay.Seven

set_option maxHeartbeats 5000000

def output (c : Bool) := carry c false true alt

/-- Every finite part of the infinite first sweep repeats on the same
two initial patches. The return time may grow with the part selected. -/
theorem returns (c : Bool) (n k : Nat) :
    let t := 4^(n+2)*k
    ∀i, i<n →
      let j := 5+2*i
      let s := t+i+3
      wave c s j=output c i ∧ wave c s (j+1)=false ∧
      wave c s (j+2)=alt i ∧ wave c (s+1) (j+2)=output c (i+1) := by
  have h := relay c false true alt n k (seed false)
  unfold device at h
  rw [sameSeed] at h
  exact h

theorem endless (c : Bool) (i : Nat) :
    let j := 5+2*i
    let s := i+3
    wave c s j=output c i ∧ wave c s (j+1)=false ∧
    wave c s (j+2)=alt i ∧ wave c (s+1) (j+2)=output c (i+1) := by
  simpa only [Nat.mul_zero,Nat.zero_add] using returns c (i+1) 0 i (by omega)

theorem sensitive (i : Nat) : output false i ≠ output true i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [output,output,carry,carry]
    exact fun h => ih (Bool.xor_right_inj.mp h)

/-- First the value on ray five is written, then it changes while
the pin distinction is preserved. Every later write is used immediately. -/
def event (i : Nat) : Event := ⟨5+2*i, if i=0 then 2 else i+3⟩

def past : Nat → List Event
  | 0 => [⟨3,1⟩,⟨1,0⟩]
  | i+1 => event i :: past i

private theorem beginPath : Path wave 1 (past 0) (event 0) := by
  have p : Path wave 1 [] ⟨1,0⟩ := .root (by unfold Diff;decide +kernel)
  have a : Link wave ⟨1,0⟩ 3 0 := by
    refine ⟨⟨by decide,by decide⟩,⟨Nat.le_refl _,?_⟩,by decide +kernel,by decide +kernel⟩
    intro t _ hi
    rw [show t=0 by omega]
    exact p.written
  have q := Path.write p a
  have b : Link wave ⟨3,1⟩ 5 1 := by
    refine ⟨⟨by decide,by decide⟩,⟨Nat.le_refl _,?_⟩,by decide +kernel,by decide +kernel⟩
    intro t lo hi
    change 1≤t at lo
    rw [show t=1 by omega]
    exact q.written
  exact .write q b

theorem chain (i : Nat) : Path wave 1 (past i) (event i) := by
  induction i with
  | zero => exact beginPath
  | succ i ih =>
    have link : Link wave (event i) (5+2*i+2) (i+3) := by
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
      · change 5+2*i<5+2*i+2;omega
      · exact Nat.le_refl _
      · unfold event
        dsimp only
        split <;> omega
      · intro u lo hi
        by_cases e : u=(event i).tick
        · rw [e]
          exact ih.written
        have q : u=i+3 := by
          unfold event at lo e
          dsimp only at lo e
          by_cases h0 : i=0 <;> simp only [h0,if_true,if_false] at lo e <;> omega
        rw [q]
        change wave false (i+3) (5+2*i)≠wave true (i+3) (5+2*i)
        rw [(endless false i).1,(endless true i).1]
        exact sensitive i
      · exact (endless false i).2.2.1.trans (endless true i).2.2.1.symm
      · intro c
        change wave c (i+3+1) (5+2*i+2)=(wave c (i+3) (5+2*i+2) ^^ wave c (i+3) (5+2*i))
        rw [(endless c i).2.2.2,(endless c i).2.2.1,(endless c i).1]
        rfl
    have e : event (i+1)=⟨5+2*i+2,i+3+1⟩ := by
      rw [event,if_neg (by omega),show 5+2*(i+1)=5+2*i+2 by omega,
        show i+1+3=i+3+1 by omega]
    rw [e,past]
    exact .write ih link

end Rule30.WriteChain.Scan.Relay.Seven
