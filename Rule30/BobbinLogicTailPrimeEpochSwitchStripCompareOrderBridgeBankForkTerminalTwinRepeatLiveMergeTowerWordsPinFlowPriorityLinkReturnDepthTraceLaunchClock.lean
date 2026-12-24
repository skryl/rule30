import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchNest

/-! A 13-cell local test suffices to detect this header
at the moving edge, even at arbitrarily late times.
The checked word is 1100000001000, west to east. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch
open Plan.Packed (ones ones_bit)

def key := code false false true

def hit (u : Nat) := u &&& ones 13=515

def Light (t : Nat) :=
  ∀i : Nat,i<13 → Rule30.run seed t (↑t-26+↑i)=seed (-26+↑i)

def safe (u : Nat) : Nat → Nat
  | 0 => u
  | n+1 =>
    let x := delta (safe u n)
    if x &&& ones 13=515 then 0 else x

theorem join (u n t : Nat) : safe u (n+t)=safe (safe u n) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc,safe,safe,ih]

-- Small kernel-checked subintervals keep recursion within the
-- standard build stack. No value is accepted without reduction.
set_option maxRecDepth 6000 in
set_option maxHeartbeats 30000000 in
theorem checked : safe key 8191≠0 := by
  have h512 : safe key 512=536116068898 := by
    decide +kernel
  have h1024 : safe key 1024=536116068888 := by
    rw [join key 512 512,h512]
    decide +kernel
  have h1536 : safe key 1536=536116068923 := by
    rw [join key 1024 512,h1024]
    decide +kernel
  have h2048 : safe key 2048=536116068869 := by
    rw [join key 1536 512,h1536]
    decide +kernel
  have h2560 : safe key 2560=536116068901 := by
    rw [join key 2048 512,h2048]
    decide +kernel
  have h3072 : safe key 3072=536116068894 := by
    rw [join key 2560 512,h2560]
    decide +kernel
  have h3584 : safe key 3584=536116068926 := by
    rw [join key 3072 512,h3072]
    decide +kernel
  have h4096 : safe key 4096=536116068866 := by
    rw [join key 3584 512,h3584]
    decide +kernel
  have h4608 : safe key 4608=536116068899 := by
    rw [join key 4096 512,h4096]
    decide +kernel
  have h5120 : safe key 5120=536116068889 := by
    rw [join key 4608 512,h4608]
    decide +kernel
  have h5632 : safe key 5632=536116068922 := by
    rw [join key 5120 512,h5120]
    decide +kernel
  have h6144 : safe key 6144=536116068868 := by
    rw [join key 5632 512,h5632]
    decide +kernel
  have h6656 : safe key 6656=536116068900 := by
    rw [join key 6144 512,h6144]
    decide +kernel
  have h7168 : safe key 7168=536116068895 := by
    rw [join key 6656 512,h6656]
    decide +kernel
  have h7680 : safe key 7680=536116068927 := by
    rw [join key 7168 512,h7168]
    decide +kernel
  have h8191 : safe key 8191=322592570876 := by
    rw [join key 7680 511,h7680]
    decide +kernel
  rw [h8191];decide

theorem bitKey : key &&& ones 13=515 := by decide +kernel

theorem test (u : Nat) :
    hit u ↔ ∀i : Nat,i<13 → u.testBit i=key.testBit i := by
  rw [hit,← bitKey]
  constructor
  · intro h i l
    have f := congrArg (fun q : Nat => q.testBit i) h
    simpa only [Nat.testBit_and,ones_bit,decide_eq_true l,Bool.and_true] using f
  intro h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_and,ones_bit]
  by_cases e : i<13
  · rw [h i e]
  rw [decide_eq_false e];simp

theorem check (t : Nat) : Light t ↔ hit (travel key t) := by
  rw [test]
  have f (i : Nat) : Rule30.run seed t (↑t-26+↑i)=(travel key t).testBit i := by
    rw [show ↑t-26+↑i=↑t+(-26+↑i) by omega,← Bridge.site]
    exact flow original t i
  constructor
  · intro h i l
    rw [← f i,h i l]
    exact original i
  intro h i l
  rw [f,h i l]
  exact (original i).symm

theorem avoid {u n : Nat} (h : safe u n≠0) :
    safe u n=travel u n ∧ ∀t : Nat,0<t → t≤n → ¬hit (travel u t) := by
  induction n with
  | zero => exact ⟨rfl,fun _ _ _ => by omega⟩
  | succ n ih =>
    have g : safe u n≠0 := by
      intro e
      apply h;rw [safe,e];rfl
    obtain ⟨a,b⟩ := ih g
    have f : ¬hit (travel u (n+1)) := by
      intro e
      unfold hit at e
      rw [travel] at e
      apply h
      rw [safe,a];exact if_pos e
    refine ⟨?_,?_⟩
    · rw [safe,a]
      exact if_neg f
    intro t l r
    by_cases q : t=n+1
    · subst t;exact f
    exact b t l (by omega)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch
