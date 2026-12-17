import Rule30.TrackQuorumDFAShapes

/-! Every valid trajectory sets its assignment bit in the backward
survival masks, hence the kernel decisions exclude that trajectory. -/
namespace Rule30.TrackQuorum.DFA.Five
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {u i j b n : Nat} {p v : V}

theorem descend (h : u<span) (a : Label i) (l : b≤1)
    (e : digit u i/5=b) (f : p.atState i=j)
    (t : (v.atState j).testBit u=true) :
    (gate b (i-1) (p.atState i) v).testBit u=true := by
  rw [←f] at t
  have k : i-1<5 := by unfold Label at a;omega
  unfold digit at e
  have c := interval (lo:=b*5) (sz:=5) k h (by omega) (by omega) (by omega)
  simp only [gate,Nat.testBit_or,Nat.testBit_and,c,t,Bool.true_and,Bool.true_or]

theorem free (h : u<span) (a : Label i)
    (e : digit u i/5=1-b) (f : digit u i%5+1=j)
    (t : (v.atState j).testBit u=true) (q : Nat) :
    (gate b (i-1) q v).testBit u=true := by
  have k : i-1<5 := by unfold Label at a;omega
  have y : Label j := by unfold Label;omega
  unfold digit at e f
  have c := interval (lo:=(1-b)*5+(j-1)) (sz:=1) k h (by omega) (by omega) (by omega)
  rcases labels y with rfl|rfl|rfl|rfl|rfl <;>
    simp only [V.atState,Nat.reduceSub,Nat.add_zero] at t c <;>
    simp [gate,Nat.testBit_or,Nat.testBit_and,t,c]

theorem backward (h : u<span) (a : Label i) (l : b≤1)
    (e : Edge p u i b j) (t : (v.atState j).testBit u=true) :
    ((roll b p v).atState i).testBit u=true := by
  have f : (roll b p v).atState i=gate b (i-1) (p.atState i) v := by
    rcases labels a with rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [f]
  rcases e with ⟨c,d⟩|⟨c,d⟩
  · exact descend h a l c d t
  exact free h a c d t _

theorem active (h : u<span) (r : Nat → Nat)
    (a : ∀k,k≤172 → Label (r k))
    (f : ∀k,k<172 → Edge p u (r (k+1)) ((record >>> k)%2) (r k))
    (l : n≤172) : ((loop p n).atState (r n)).testBit u=true := by
  induction n with
  | zero =>
    have c : fill.testBit u=true := by
      rw [fill,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true h]
    rcases labels (a 0 l) with t|t|t|t|t <;> rw [t] <;> exact c
  | succ n ih =>
    rw [loop]
    exact backward h (a _ l) (by omega) (f n l) (ih (by omega))

theorem impossible (m : p∈representatives) (h : u<span) (r : Nat → Nat)
    (a : ∀k,k≤172 → Label (r k))
    (f : ∀k,k<172 → Edge p u (r (k+1)) ((record >>> k)%2) (r k)) : False := by
  obtain ⟨n,l,e⟩ := exhausted m
  have t := active h r a f l
  have g : (check p n).testBit u=true := by
    rcases labels (a n l) with c|c|c|c|c <;> rw [c,V.atState] at t <;>
      simp [check,Nat.testBit_or,t]
  rw [e] at g
  simp at g

end Rule30.TrackQuorum.DFA.Five
