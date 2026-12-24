import Rule30.CouplerStripeSelectBankVoteTrackPath

/-! From the endpoint of the ride the first result
is two sites east after three or four ticks. The neighboring
guard locates the second result after at most five more ticks. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Track
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

def beginAt (t : Nat) (a : Bool) := t+3+a.toNat

def guard (x : Row) (t : Nat) (i : Int) (a : Bool) (d : Nat) :=
  Rule30.run x (beginAt t a+d) (i+3+↑d)

structure Capture (x : Row) (t : Nat) (i : Int) (a u v : Bool) (d : Nat) : Prop where
  bounded : d≤4
  earlier : ∀e : Nat,e<d → guard x t i a e=true
  openAt : guard x t i a d=false
  left : Rule30.run x (beginAt t a) (i+2)=u
  right : Rule30.run x (beginAt t a+d+1) (i+2+↑d)=v

variable {x : Row} {t s k m d e : Nat} {i : Int} {a b u v w : Bool}

theorem fixed (h : Capture x t i a u v d) (g : Capture x t i a b w e) :
    d=e ∧ u=b ∧ v=w := by
  have z : d=e := by
    by_cases l : d<e
    · have r := g.earlier d l
      rw [h.openAt] at r
      contradiction
    by_cases y : e<d
    · have r := h.earlier e y
      rw [g.openAt] at r
      contradiction
    omega
  subst e
  exact ⟨rfl,h.left.symm.trans g.left,h.right.symm.trans g.right⟩

theorem launch (s k : Nat) (a : Bool) :
    beginAt (s+k) a=Rise.start s k a := by
  unfold beginAt Rise.start Flow.begin Depth.finish
  omega

theorem movingGuard (x : Row) (s k : Nat) (a : Bool) (d : Nat) :
    guard x (s+k) (post k a (s+k)) a d=right x (Rise.start s k a+d) (Depth.slot k+1) := by
  rw [guard,launch]
  unfold right
  congr 1
  unfold post Depth.spot Depth.slot Rise.start Flow.begin Depth.finish
  omega

theorem capture (h : Pivot.Enabled x) (c : Clock x s) (l : 8≤k)
    (g : Flow.Link x s k true a) :
    ∃d,Capture x (s+k) (post k a (s+k)) a (Rise.first x s k a) (Rise.second x s k a) d := by
  obtain ⟨n,v⟩ := (Pivot.decides h.state s c.1).mp c.2.1
  have u := Pivot.east (Pivot.atAsk h.state n)
  rw [←v] at u
  let d := Flow.pause x 31 (Depth.slot k) (Rise.start s k a) 0
  have e := (g.chain.issued 0).toFirst
  rw [Flow.site,Int.natCast_zero,Int.sub_zero,Flow.date] at e
  refine ⟨d,Rise.short g u l,?_,?_,?_,?_⟩
  · intro r y
    rw [movingGuard]
    exact e.waiting r y
  · rw [movingGuard]
    exact e.openAt
  · rw [launch,Rise.readFirst,Rise.primary]
    unfold right
    congr 1
    unfold post Depth.spot Depth.slot Rise.start Flow.begin Depth.finish
    omega
  rw [launch,Rise.readSecond,Rise.secondary,Rise.follow,Flow.nextDate,Flow.date,Flow.endAt]
  unfold right
  congr 1
  unfold d post Depth.spot Depth.slot Rise.start Flow.begin Depth.finish
  omega

end Rule30.WriteChain.Select.Bank.Vote.Track
