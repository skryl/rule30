import Rule30.BobbinRelayRailTwinStageTurnGatedParityHeadSignal

/-!
Induction over all complete pulses excludes every off-phase alarm.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Tape} {n i j : Nat} {p : Bool}

theorem odd_add (i j : Nat) : odd (i+j)=(odd i ^^ odd j) := by
  unfold odd
  rcases (show i%2=0 ∨ i%2=1 by omega) with a|a <;>
    rcases (show j%2=0 ∨ j%2=1 by omega) with b|b <;> rw [a,b] <;>
      first | rw [decide_eq_true (by omega)];rfl | rw [decide_eq_false (by omega)];rfl

theorem odd_mul (i : Nat) : odd (15*i)=odd i := by
  unfold odd
  rw [show 15*i%2=i%2 by omega]

theorem combine (h : Covered x n p i) (k : Covered (steps x i) n (p ^^ odd i) j) :
    Covered x n p (i+j) := by
  intro t r
  by_cases u : t<i
  · exact h _ u
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show i≤t by omega)
  rw [steps_add,odd_add]
  have e : (p ^^ (odd i ^^ odd m))=((p ^^ odd i) ^^ odd m) := by
    cases p <;> cases odd i <;> cases odd m <;> rfl
  rw [e]
  exact k _ (by omega)

theorem entire (l : 2≤n) (h : drop x n=strip false)
    (t : trace (steps x (15*i)) n (15*i)=train pulse [] i) :
    Covered x n false (15*i) := by
  induction i with
  | zero => intro t e;omega
  | succ i ih =>
    have a : trace (steps x (15*i+15)) n (15+15*i)=pulse ++ train pulse [] i := by
      rw [Nat.add_comm 15 (15*i),←Nat.mul_succ]
      exact t
    rw [Profile.join,steps_add,reverse_cancel] at a
    obtain ⟨e,f⟩ := List.append_inj a (size _ _ 15)
    rw [Nat.mul_succ]
    apply combine (ih f)
    apply waiting l
    · rw [Repeat.before,f,h,cycles,odd_mul,Bool.false_xor]
    rw [Future,List.length_reverse,List.reverse_reverse]
    exact e

theorem strips (l : 2≤n) (h : drop x n=strip false)
    (t : trace (steps x (15*i)) n (15*i)=past pulse (15*i))
    (a : Future (steps x (15*i)) n (lead p)) :
    Covered x n false (15*i+28) ∧
    Parity.Ready (steps x (15*i)) n (odd i) p := by
  have e : past pulse (15*i)=train pulse [] i := by
    unfold past part
    rw [show 15*i%15=0 by omega,show 15*i/15=i by omega]
    rfl
  rw [e] at t
  have r : Parity.Ready (steps x (15*i)) n (odd i) p :=
    ⟨l,by rw [Repeat.before,t,h,cycles],a⟩
  refine ⟨combine (entire l h t) ?_,r⟩
  rw [odd_mul,Bool.false_xor]
  exact nearing r

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
