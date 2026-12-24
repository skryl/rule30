import Rule30.CounterBranchRelayOutcomes

/-! The multiplexer also appears at a fixed ray before a NOR write. Neither the common control nor the target needs a data-dependent observer. -/
namespace Rule30.CounterBranch.Relay
open Carrier (Agree ray)
open Transit.Wake
open WriteChain.Bank.ForkCheck (pulse mask)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

structure Contact (q r s : Bool) : Prop where
  period : Closed (ray (input q r s) time) 24 22508
  shared : ray (input q r s) (time+3) 22501=mux q r s
  guard : ray (input q r s) time 22505=true
  control : ray (input q r s) time 22506=mux q r s
  target : ray (input q r s) time 22507=old q r s
  pass : ∀j : Int,22501≤j → j<22508 → ∃t : Nat,t<24 ∧ ray (input q r s) (time+t) j=true

theorem receiver (q r s : Bool) : Contact q r s := by
  let w := blocks (word q r s) 7704
  have a : holds (word q r s) time w := play _ _
  have h : contact q r s w=true := by
    have b := verified q r
    simp only [checked,test,Bool.and_eq_true] at b
    cases s
    · exact b.1.1.2
    exact b.1.2
  simp only [contact,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨b,c⟩,d⟩,e⟩,f⟩,g⟩ := h
  have m : time%6=0 := by decide
  have z := same (several a m 24) a (by decide) b (by decide)
  rw [Carrier.add,show (↑(22509:Nat)-1:Int)=22508 by decide] at z
  refine ⟨z,(read (several a m 3) (j:=22501) (by decide)).trans c,
    (read a (j:=22505) (by decide)).trans d,
    (read a (j:=22506) (by decide)).trans e,(read a (j:=22507) (by decide)).trans f,?_⟩
  intro k lo hi
  simp only [path,beq_iff_eq] at g
  have r := congrArg (fun u => Nat.testBit u (k+134).toNat) g
  simp only [Nat.testBit_and,Nat.testBit_or,chop,
    decide_eq_false (show ¬ (k+134).toNat<22501+134 by omega),
    decide_eq_true (show (k+134).toNat<22509+133 by omega),Bool.and_true,Bool.or_false] at r
  obtain ⟨t,l,u⟩ := signal r
  rw [several a m t _ (by omega),show (↑(k+134).toNat:Int)-134=k by omega] at u
  exact ⟨t,l,u⟩

def nor (a b : Bool) := !(a || b)

theorem Contact.action {q r s : Bool} (h : Contact q r s) (n : Nat) :
    let x := input q r s
    let t := time+24*n
    ray x t 22506=mux q r s ∧ ray x t 22507=old q r s ∧
    ray x (t+1) 22507=nor (ray x t 22506) (ray x t 22507) ∧
    ray x (t+3) 22501=mux q r s := by
  have ret := h.period.multiple n
  have a : ∀j : Int,j≤22508 →
      ray (input q r s) (time+24*n) j=ray (input q r s) time j := by
    rw [Carrier.add _ time]
    exact ret
  have b := ret.repeat 3 22501 (by decide)
  rw [←Carrier.add,←Carrier.add,show time+(3+24*n)=time+24*n+3 by omega] at b
  refine ⟨(a 22506 (by decide)).trans h.control,(a 22507 (by decide)).trans h.target,?_,b.trans h.shared⟩
  rw [Carrier.advance,show (22507:Int)-2=22505 by decide,show (22507:Int)-1=22506 by decide,
    a 22505 (by decide),h.guard,localRule,nor,Bool.true_xor]

theorem coverage (a b : Bool) :
    ∃q r s : Bool,∀n, ray (input q r s) (time+24*n) 22506=a ∧
      ray (input q r s) (time+24*n) 22507=b := by
  obtain ⟨q,r,s,g,h⟩ := (show ∀u v : Bool,∃q r s : Bool,
      mux q r s=u ∧ old q r s=v by decide) a b
  refine ⟨q,r,s,fun n => ?_⟩
  have y := (receiver q r s).action n
  exact ⟨y.1.trans g,y.2.1.trans h⟩

end Rule30.CounterBranch.Relay
