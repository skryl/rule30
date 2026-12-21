import Rule30.BobbinLogicReturnCyclerTwinStreamAnswer

/-! A bank of two highs can grow exponentially during a scan. The
corresponding binary input is polynomial in the number of pairs
of bits. The sweep bound counts no individual binary commands. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def alternating : Nat → Word
  | 0 => []
  | n+1 => alternating n++[false,true]

theorem alternatingLength (n : Nat) : (alternating n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [alternating,List.length_append,ih,Nat.mul_succ]
    rfl

theorem large (n : Nat) : 2^n≤(run seed (alternating n)).length := by
  induction n with
  | zero => exact (show 1≤2 by decide)
  | succ n ih =>
    rw [alternating,runJoin,size,run,run,run,tallyStep,tallyStep,add,add,Nat.pow_succ]
    rw [size] at ih
    omega

theorem expands (e : Tape) (n : Nat) :
    let w := alternating n
    let x := install e seed w
    x.length≤10+(20*(2*n)+5)*allowance e (5*(2*n)) ∧
      2^n≤(read x (stamp x (10*n))).ones.length := by
  dsimp only
  have h := quartic e seed (alternating n)
  rw [alternatingLength] at h
  refine ⟨h,?_⟩
  have j := endAt e seed (alternating n)
  dsimp only at j
  rw [alternatingLength,←Nat.mul_assoc] at j
  rw [show 10=5*2 from rfl,j]
  simp only [bank,List.length_append,List.length_map]
  have i := large n
  omega

theorem byThen {p : Digit} {w : Tape} (n : Nat) (h : test true n p w=true) :
    (turns ⟨p,w⟩ n).ones=[] := by
  induction n generalizing p w with
  | zero => simpa [test,agrees,turns] using h
  | succ n ih =>
    rw [test,Exact.sendFast.eq,Bool.or_eq_true] at h
    rcases h with h|h
    · have i : w=[] := by simpa [agrees] using h
      subst w
      have j : turns ⟨p,[]⟩ (n+1)=⟨p,[]⟩ := by
        suffices ∀k,turns ⟨p,[]⟩ k=⟨p,[]⟩ from this _
        intro k
        induction k with
        | zero => rfl
        | succ k g => rw [turns,g];rfl
      rw [j]
    · rw [Nat.add_comm n 1,turns.add]
      change (turns (send p w) n).ones=[]
      cases e : send p w with
      | mk q v =>
        rw [e] at h
        exact ih h

theorem deadline (f : Digit → Bool) (v w : Word) :
    let x := boot (answer f) v w
    line source x (stamp x (5*w.length+72))=[] ↔ f (phase (run v w).length)=true := by
  dsimp only
  constructor
  · intro h
    have a := (decides f v w).mp ⟨_,h⟩
    rwa [size,tallyRun]
  intro h
  let p := phase (run v w).length
  have a := table (f 0) (f 1) (f 2) (f 3) (f 4) p
  have i : get (f 0) (f 1) (f 2) (f 3) (f 4) p=f p := by
    rcases (show ∀p : Digit,p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 by decide) p with
      r|r|r|r|r <;> rw [r] <;> rfl
  change f p=true at h
  rw [i,h] at a
  have g : (turns (result (answer f) v w) 8).ones=[] := byThen 8 a
  have d := continues (answer f) v w 7
  dsimp only at d
  rw [show 5*w.length+72=5*w.length+64+7+1 by omega,stamp,produced,d,
    show 1+7=8 from rfl,g]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream
