import Rule30.GridRevisitPhaseDelayScan

/-!
The idle word at a stationary site has period 9966. Neither of the
two 17-cell report words occurs at any of the idle times.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Scan
open HiddenFollow.Phase

def idle (t b : Nat) :=
  let d := t+174-b
  let m := d/4983
  let k := d%4983
  let p := 18+32*m+t
  if k<1194 then (body true p).testBit (1193-k)
  else (Unary.body (loop m) (p+13)).testBit (4982-k)

theorem shift (t b : Nat) (l : b<17) : idle (t+9966) b=idle t b := by
  simp only [idle,show (t+9966+174-b)/4983=(t+174-b)/4983+2 by omega,
    show (t+9966+174-b)%4983=(t+174-b)%4983 by omega]
  let m := (t+174-b)/4983
  have h : loop (m+2)=loop m := by rw [loop,loop,show (m+2)%2=m%2 by omega]
  have e : 18+32*(m+2)+(t+9966)=18+32*m+t+34*295 := by omega
  rw [e,h,body,body,Unary.body,Unary.body,
    Nat.add_mul_mod_self_left,show 18+32*m+t+34*295+13=18+32*m+t+13+34*295 by omega,
    Nat.add_mul_mod_self_left]

def rejects (t : Nat) (d : Bool) : Nat → Bool
  | 0 => false
  | k+1 => decide (idle t k≠(pattern d).testBit k) || rejects t d k

theorem mismatch {t n : Nat} {d : Bool} (h : rejects t d n=true) :
    ∃i,i<n ∧ idle t i≠(pattern d).testBit i := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [rejects,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with p|p
    · exact ⟨n,by omega,p⟩
    obtain ⟨i,l,e⟩ := ih p
    exact ⟨i,by omega,e⟩

set_option exponentiation.threshold 4100
set_option maxRecDepth 90000
set_option maxHeartbeats 200000000
set_option Elab.async false

def part (n : Nat) : Prop :=
  ∀r : Fin 302, ∀d, rejects (302*n+r.val) d 17=true

private theorem batch0 : part 0 := by unfold part; decide +kernel
private theorem batch1 : part 1 := by unfold part; decide +kernel
private theorem batch2 : part 2 := by unfold part; decide +kernel
private theorem batch3 : part 3 := by unfold part; decide +kernel
private theorem batch4 : part 4 := by unfold part; decide +kernel
private theorem batch5 : part 5 := by unfold part; decide +kernel
private theorem batch6 : part 6 := by unfold part; decide +kernel
private theorem batch7 : part 7 := by unfold part; decide +kernel
private theorem batch8 : part 8 := by unfold part; decide +kernel
private theorem batch9 : part 9 := by unfold part; decide +kernel
private theorem batch10 : part 10 := by unfold part; decide +kernel
private theorem batch11 : part 11 := by unfold part; decide +kernel
private theorem batch12 : part 12 := by unfold part; decide +kernel
private theorem batch13 : part 13 := by unfold part; decide +kernel
private theorem batch14 : part 14 := by unfold part; decide +kernel
private theorem batch15 : part 15 := by unfold part; decide +kernel
private theorem batch16 : part 16 := by unfold part; decide +kernel
private theorem batch17 : part 17 := by unfold part; decide +kernel
private theorem batch18 : part 18 := by unfold part; decide +kernel
private theorem batch19 : part 19 := by unfold part; decide +kernel
private theorem batch20 : part 20 := by unfold part; decide +kernel
private theorem batch21 : part 21 := by unfold part; decide +kernel
private theorem batch22 : part 22 := by unfold part; decide +kernel
private theorem batch23 : part 23 := by unfold part; decide +kernel
private theorem batch24 : part 24 := by unfold part; decide +kernel
private theorem batch25 : part 25 := by unfold part; decide +kernel
private theorem batch26 : part 26 := by unfold part; decide +kernel
private theorem batch27 : part 27 := by unfold part; decide +kernel
private theorem batch28 : part 28 := by unfold part; decide +kernel
private theorem batch29 : part 29 := by unfold part; decide +kernel
private theorem batch30 : part 30 := by unfold part; decide +kernel
private theorem batch31 : part 31 := by unfold part; decide +kernel
private theorem batch32 : part 32 := by unfold part; decide +kernel

private theorem quiet (q : Nat) (h : q<33) : part q := by
  by_cases h0 : q=0
  · rw [h0];exact batch0
  by_cases h1 : q=1
  · rw [h1];exact batch1
  by_cases h2 : q=2
  · rw [h2];exact batch2
  by_cases h3 : q=3
  · rw [h3];exact batch3
  by_cases h4 : q=4
  · rw [h4];exact batch4
  by_cases h5 : q=5
  · rw [h5];exact batch5
  by_cases h6 : q=6
  · rw [h6];exact batch6
  by_cases h7 : q=7
  · rw [h7];exact batch7
  by_cases h8 : q=8
  · rw [h8];exact batch8
  by_cases h9 : q=9
  · rw [h9];exact batch9
  by_cases h10 : q=10
  · rw [h10];exact batch10
  by_cases h11 : q=11
  · rw [h11];exact batch11
  by_cases h12 : q=12
  · rw [h12];exact batch12
  by_cases h13 : q=13
  · rw [h13];exact batch13
  by_cases h14 : q=14
  · rw [h14];exact batch14
  by_cases h15 : q=15
  · rw [h15];exact batch15
  by_cases h16 : q=16
  · rw [h16];exact batch16
  by_cases h17 : q=17
  · rw [h17];exact batch17
  by_cases h18 : q=18
  · rw [h18];exact batch18
  by_cases h19 : q=19
  · rw [h19];exact batch19
  by_cases h20 : q=20
  · rw [h20];exact batch20
  by_cases h21 : q=21
  · rw [h21];exact batch21
  by_cases h22 : q=22
  · rw [h22];exact batch22
  by_cases h23 : q=23
  · rw [h23];exact batch23
  by_cases h24 : q=24
  · rw [h24];exact batch24
  by_cases h25 : q=25
  · rw [h25];exact batch25
  by_cases h26 : q=26
  · rw [h26];exact batch26
  by_cases h27 : q=27
  · rw [h27];exact batch27
  by_cases h28 : q=28
  · rw [h28];exact batch28
  by_cases h29 : q=29
  · rw [h29];exact batch29
  by_cases h30 : q=30
  · rw [h30];exact batch30
  by_cases h31 : q=31
  · rw [h31];exact batch31
  rw [show q=32 by omega];exact batch32

theorem blank (t : Nat) (d : Bool) : ∃b,b<17 ∧ idle t b≠(pattern d).testBit b := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases g : t<9966
    · have z := quiet (t/302) (by omega) ⟨t%302,by omega⟩ d
      simp only [show 302*(t/302)+t%302=t by omega] at z
      exact mismatch z
    obtain ⟨i,l,e⟩ := ih (t-9966) (by omega)
    refine ⟨i,l,?_⟩
    rw [show t=t-9966+9966 by omega,shift _ _ l]
    exact e

end Rule30.Grid.Revisit.PhaseCounter.Delay.Scan
