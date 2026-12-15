import Rule30.QuickStopFreeFreshGate

/-! A later trial on the running oscillator. One bit prepared at
initial site 514 remains outside the local neighborhood through tick
308. Only then compare the unmodified row to a site 26 intervention.
Both unmodified rows and one edited row stay in phase forever. -/
namespace Rule30.Quick.Stop.Free.Port.Fresh

def far (b : Bool) := seed ^^^ (if b then 2^513 else 0)
def start (b : Bool) := seedRow (far b)
def contact (b : Bool) := run (start b) 308
def row26 (b : Bool) := toggle (contact b)
def trial26 (b : Bool) := raw (far b) 28 ^^^ 2^25

set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

private theorem check :
    (∀ b : Bool,far b%2^20=0xa5a8e ∧ far b%2^35=(state false).get 0 ∧
      clear (far b) 28=true ∧ sample (raw (far b) 28)=42) ∧
    (clear (trial26 false) 84=true ∧ raw (trial26 false) 84%2^35=(state false).get 21) ∧
    (clear (trial26 true) 113=true ∧ sample (raw (trial26 true) 113)=125) := by
  decide +kernel

theorem running (b : Bool) : Neutral (start b) :=
  (Port.init (check.1 b).1).neutral (i:=⟨0,by decide⟩) (east _ _) (check.1 b).2.1

theorem remote (i : Int) : start false i≠start true i ↔ i=514 := by
  by_cases g : i≤0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [start,start,seedRow,seedRow,Decade.west,Decade.west]
    simp;omega
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  simp only [start,seedRow,Decade.east,far,if_true,if_false,Nat.testBit_xor,
    Nat.testBit_two_pow,Nat.zero_testBit,Bool.xor_false]
  by_cases h : j=513
  · subst j
    decide
  rw [decide_eq_false (by omega),Bool.xor_false]
  simp;omega

theorem local_copy (t : Nat) (i : Int) (h : i+↑t<514) :
    run (start false) t i=run (start true) t i := by
  apply light_cone
  intro j _ u
  exact Classical.byContradiction (fun v => by have := (remote j).mp v;omega)

theorem aligned (b : Bool) : Primed (row26 b) ∧ ∀ n,Upper (row26 b) n (trial26 b) := by
  have a := (running b).primed
  have h (n : Nat) : Upper (contact b) n (raw (far b) 28) := by
    have u := a.path (w:=n+27) (east _ _) (by omega) (check.1 b).2.2.1
    exact fun i e => u.2.1 i (by omega)
  exact ⟨primed ((running b).returned 28).primed,fun n => upper (h n)⟩

theorem first_choice (b : Bool) :
    operand (contact b)=42 ∧ operand (row26 b)=10 ∧ delay (row26 b)=0 := by
  have a := (running b).primed
  have u := a.path (w:=27) (east _ _) (by decide) (check.1 b).2.2.1
  have h : operand (contact b)=42 := (u.2.1.read (by decide)).trans (check.1 b).2.2.2
  rw [row26,delay,inversion,h]
  decide

theorem cold_contact : Silent (row26 false) :=
  silence (aligned false).1 ((aligned false).2 _) check.2.1.1 (i:=⟨21,by decide⟩) check.2.1.2

theorem hot_contact : Trigger (row26 true) 113 :=
  trigger (aligned true).1 ((aligned true).2 _) check.2.2.1 check.2.2.2

end Rule30.Quick.Stop.Free.Port.Fresh
