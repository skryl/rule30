import Rule30.WatchHeadCanalCounterpointTape

/-! The productive negative admits exact marked parses at
arbitrarily late *incorrect* times. On an infinite subsequence
they even match the phase of the late true contact. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint
open Compass.Pulse (Word)

def rank (j : Nat) := 3*j+2
def singleton (j : Nat) := 36*2^(3*j)-17
def aliasTime (j : Nat) := 292*2^(3*j)-17
def falseWord : Word := [true,true,false,false,false]

variable (n j : Nat)

theorem counterfeit :
    let q := sender n true true
    Binary.parse q 3 (q.row (singleton j)) (rank j) [true]=true ∧
    Binary.Mark q [2,1,0] 2 (q.row (singleton j)) ∧
    Binary.parse q 3 (q.row (aliasTime j)) (rank j) falseWord=true ∧
    Binary.Mark q [2,1,0] 2 (q.row (aliasTime j)) ∧
    ¬Binary.Report q [2,1,0] 2 (rank j) 0 := by
  let q := sender n true true
  have l : 0<2^(3*j) := Nat.two_pow_pos _
  have h : q.E=17 := rfl
  have s : q.E+singleton j=Binary.age (rank j) [true] := by
    rw [h,singleton,Binary.age,rank,Nat.pow_add,show 2*Binary.body [true]+5=9 by decide]
    omega
  have t : q.E+aliasTime j=Binary.age (rank j) falseWord := by
    rw [h,aliasTime,Binary.age,rank,Nat.pow_add,show 2*Binary.body falseWord+5=73 by decide]
    omega
  have w : Binary.capacity q 3 (rank j)=4+(3*j+2)*2 := by
    have lo : 4≤Nat.log2 17 := (Nat.le_log2 (by decide)).mpr (by decide)
    have hi : Nat.log2 17<5 := (Nat.log2_lt (by decide)).mpr (by decide)
    rw [Binary.capacity,h,show Nat.log2 17=4 by omega];rfl
  have a := (Binary.parsed q (m:=3) s
    (by rw [w];change 1≤_;omega) _ _).mpr ⟨rfl,rfl⟩
  have b := (Binary.parsed q (m:=3) t
    (by rw [w];change 5≤_;omega) _ _).mpr ⟨rfl,rfl⟩
  have p : rank j%3=2 := by unfold rank;omega
  exact ⟨a,⟨_,[],p,a⟩,b,⟨_,[true,false,false,false],p,b⟩,
    fun e => ((report n true true (rank j)).mp e).1 rfl⟩

private theorem dates11 (j : Nat) :
    time true true (3*j)=2*(17*2^(3*j)-17) ∧
    time true true (3*j+1)=2*(58*2^(3*j)-17) := by
  have a := (productive j).1
  have b := (productive j).2.2.1
  unfold time Binary.elapsed
  rw [←current,a,b,show Binary.age 0 [true,true]=17 by decide,
    Binary.age,Binary.age,Nat.pow_add,
    show 2*Binary.body [true,true]+5=17 by decide,
    show 2*Binary.body [true,false,true]+5=29 by decide]
  omega

theorem during :
    time true true (3*j)<2*singleton j ∧ 2*singleton j<time true true (3*j+1) ∧
    time true true (3*(j+1))<2*aliasTime j ∧ 2*aliasTime j<time true true (3*(j+1)+1) := by
  have l : 0<2^(3*j) := Nat.two_pow_pos _
  rw [(dates11 j).1,(dates11 j).2,(dates11 (j+1)).1,(dates11 (j+1)).2,
    singleton,aliasTime,Nat.mul_succ,Nat.pow_add]
  omega

theorem aligned :
    2*aliasTime (4*j)%13=550%13 ∧ 2*aliasTime (4*j)≥550+j := by
  have v : 2^(3*(4*j))%13=1 ∧ j+1≤2^(3*(4*j)) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 3*(4*(j+1))=3*(4*j)+12 by omega,Nat.pow_add]
      omega
  unfold aliasTime
  omega

theorem sameDate :
    let q := sender n true true
    Binary.parse q 3 (q.row 275) 2 falseWord=true ∧ Binary.Mark q [2,1,0] 2 (q.row 275) ∧
    run q.x 550 (site n+4468)=true ∧ Prime.Wire.regular n (run q.x) :=
  ⟨(counterfeit n 0).2.2.1,(counterfeit n 0).2.2.2.1,(same n true).2,forever n _ _ rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint
