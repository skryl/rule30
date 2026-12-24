import Rule30.CouplerStripeSelectBankVoteRiseStrip

/-! Both the flipped payload and the next computed
answer are already on the field before the doubled launch.
The first transfer waits at most four ticks. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {x : Row} {k m s : Nat} {a : Bool}

theorem budget (g : Depth.Gap (Depth.field true m) k a) : k+11≤Depth.period m := by
  have h : 28≤Depth.period m := by
    have u : 0<2^m := Nat.pow_pos (by decide)
    unfold Depth.period
    omega
  have v := border (Depth.period m) h (by unfold Depth.period;omega)
  have z : Depth.field true m (22-2*↑(Depth.period m))=true := by
    rw [Depth.field,Switch.Register.west,Int.sub_add_cancel,v]
  have u := Depth.nearSpot k a
  by_cases e : k+11≤Depth.period m
  · exact e
  rw [g.clear _ (by omega) (by omega)] at z
  contradiction

theorem support (h : Depth.Gap x k a) (u : Shared 0 x (Depth.base true)) (l : 8≤k) :
    ∃d : Nat,1≤d ∧ d≤4 ∧ right x (Depth.finish k a) (Depth.slot k+1+↑d)=true := by
  have b := Depth.halfLine h u
  cases a
  · have z := (near (k+3) (by omega)).1
    refine ⟨3,by decide,by decide,?_⟩
    rw [b.after _ _ (by simp [Depth.slot,Depth.spot]),Switch.Register.west,
      show Depth.slot k+1+↑(3:Nat)+2*↑(Depth.finish k false)=9 by
        simp [Depth.slot,Depth.finish];omega]
    exact z
  obtain ⟨i,y,v,z⟩ := (near (k+4) (by omega)).2
  let d := (i-8).toNat
  have p : (↑d:Int)=i-8 := by unfold d;omega
  refine ⟨d,by omega,by omega,?_⟩
  rw [b.after _ _ (by simp [Depth.slot,Depth.spot];omega),Switch.Register.west,
    show Depth.slot k+1+↑d+2*↑(Depth.finish k true)=i by
      simp [Depth.slot,Depth.finish];omega]
  exact z

def start (s k : Nat) (a : Bool) := Flow.begin s k a
def follow (x : Row) (s k : Nat) (a : Bool) :=
  Flow.date x 31 (Depth.slot k) (start s k a) 1

theorem short (h : Flow.Link x s k true a) (u : Shared 0 (right x s) (Depth.base true))
    (l : 8≤k) : Flow.pause x 31 (Depth.slot k) (start s k a) 0≤4 := by
  obtain ⟨d,z,v,b⟩ := support h.scan.address u l
  rw [←Switch.Register.add] at b
  have f := (h.chain.issued 0).waiting
  rw [Flow.site,Int.natCast_zero,Int.sub_zero,Flow.date] at f
  by_cases e : Flow.pause x 31 (Depth.slot k) (start s k a) 0≤4
  · exact e
  have e' : 4<Flow.pause x 31 (Depth.slot k) (Flow.begin s k a) 0 := Nat.lt_of_not_ge e
  have p : Flow.Flat x (Depth.slot k+1) (start s k a) (d-1+1) true :=
    fun i r => f i (by omega)
  have r := Flow.forced p
  rw [show d-1+1=d by omega] at r
  exact False.elim (Bool.noConfusion (b.symm.trans r))

theorem finished (h : Flow.Link x s k true a) (u : Shared 0 (right x s) (Depth.base true))
    (l : 8≤k) (v : k+11≤s) :
    start s k a<follow x s k a ∧ follow x s k a<s+s := by
  have w := short h u l
  have y : start s k a≤s+k+4 := by
    cases a <;> simp [start,Flow.begin,Depth.finish] <;> omega
  rw [follow,Flow.nextDate,Flow.date,Flow.endAt]
  omega

end Rule30.WriteChain.Select.Bank.Vote.Rise
