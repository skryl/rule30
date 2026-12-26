import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveDualCode

/-! The actual transfer path and a second, fixed-time read
independent of the duration of that path. The read occurs before
the next launch, at the same two moving sites in every round. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Dual
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] cell

def atTime (r : Store) (t i : Nat) := time 17 (encode r) t i

structure Round (x : Row) (o : Int) (t : Nat) (r : Store) : Prop where
  physical : ∀i : Nat,i<19 →
    Move x (site o 17 i) (atTime r t i) (atTime r t (i+1))
  start : atTime r t 0=t
  done : atTime r t 19<t+51
  a : atTime r t 12=t+18 ∧ cell x (t+18) (o+5)=r.a
  b : atTime r t 13=t+20 ∧ cell x (t+20) (o+4)=r.b
  c : cell x (atTime r t 16) (o+1)=r.c
  whenD : atTime r t 17=t+(24+index r)
  d : cell x (atTime r t 17) o=r.d
  live : cell x (atTime r t 17) (o+1)=(!gate r)
  immediate : atTime r t 18=atTime r t 17+1 ↔ gate r=true
  follow : atTime r t 19=atTime r t 18+1 ↔ (r.d ^^ (!gate r && (r.a || !r.b)))=true
  fixed : cell x (t+51) (o+1)=(!(next r).c) ∧ cell x (t+51) o=(next r).d
  again : Suffix x (t+128) o (encode (next r))

variable {x : Row} {o : Int} {t : Nat} {r : Store}

theorem round (h : Suffix x t o (encode r)) : Round x o t r := by
  have seg (i : Nat) (l : i<19) :
      Move x (site o 17 i) (atTime r t i) (atTime r t (i+1)) :=
    physical h (by omega) (allValid r ⟨i,l⟩)
  obtain ⟨e,f,g,j,k,m,n,p,q,s⟩ := trace r
  have z : atTime r t 12=t+18 := congrArg (t+·) e
  have y : atTime r t 13=t+20 := congrArg (t+·) g
  have l : cell x (atTime r t 17) (o+1)=(!gate r) :=
    (track h 17 17 1).trans p
  have d : cell x (atTime r t 18) o=(!(r.d ^^ (!gate r && (r.a || !r.b)))) := by
    have u := track h 17 18 0
    rw [Int.natCast_zero,Int.add_zero] at u
    exact u.trans q
  refine ⟨seg,rfl,Nat.add_lt_add_left s t,⟨z,?_⟩,⟨y,?_⟩,?_,congrArg (t+·) m,?_,l,?_,?_,?_,?_⟩
  · rw [←z]
    exact (track h 17 12 5).trans f
  · rw [←y]
    exact (track h 17 13 4).trans j
  · exact (track h 17 16 1).trans k
  · have u := track h 17 17 0
    rw [Int.natCast_zero,Int.add_zero] at u
    exact u.trans n
  · rw [(seg 17 (by decide)).immediate,show site o 17 17=o by unfold site;omega,l]
    simp
  · rw [(seg 18 (by decide)).immediate,show site o 17 18+1=o by unfold site;omega,d]
    simp
  · have u := h.after 51 0
    rw [Int.natCast_zero,Int.add_zero] at u
    exact ⟨(h.after 51 1).trans (sample r).1,u.trans (sample r).2⟩
  rw [←step]
  exact h.after 128

def advance (r : Store) : Nat → Store
  | 0 => r
  | m+1 => next (advance r m)

theorem launch (h : Suffix x t o (encode r)) (m : Nat) :
    Suffix x (t+128*m) o (encode (advance r m)) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [advance,Nat.mul_succ,←Nat.add_assoc]
    exact (round ih).again

theorem always (y : Row) (o : Int) (r : Store) (m : Nat) :
    Round (install y o (encode r)) o (128*m) (advance r m) := by
  apply round
  simpa using launch (load y o (encode r)) m

theorem finite (y : Row) (o : Int) (r : Store) :
    let x := install y o (encode r)
    (∀i : Int,i<o → x i=y i) ∧ (∀i : Int,o+25<i → x i=false) := by
  constructor
  · intro i l
    exact if_pos l
  intro i l
  dsimp only [install]
  rw [if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (layout r).1
    (Nat.pow_le_pow_right (by decide) (by omega)))

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Dual
