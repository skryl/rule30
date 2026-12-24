import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepJoinGuide

/-!
After dispatch, equality of positions at any positive time is equivalent to selecting the width ray. Earlier coincidences are excluded.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- No observer state is consulted by this test. -/
def Contact (x : Row) := ∃s,0<s ∧ (reader x s).1=(pilot x s).1

variable {x : Row} {F t s w i : Nat} {p c : Bool}

theorem apart (b : Clear x t F) (h : Head.Front x (-951) t p c)
    (k : cursor x t=site t (Head.front p))
    (a : Alarm x t (cursor x t) p w i)
    (l : ray w+i<F) (v : 0<s) :
    (pilot x s).1<(reader x s).1 := by
  by_cases u : s≤t
  · rw [before h u]
    exact b.earlier s v u
  rw [b.later _ (by omega)]
  by_cases g : s<t+21
  · let d := s-t
    have r : s=t+d := by unfold d;omega
    rw [r,traveling h (by unfold d;omega) (by unfold d;omega),k]
    dsimp only
    have j : 123<F := by unfold ray at l;omega
    cases p <;> simp only [Head.front,site,entry,d] <;> simp <;> omega
  by_cases f : s≤date t w
  · let n := s-(t+21)
    have e : n≤w := by unfold date at f;unfold n;omega
    rw [show s=date t n by unfold date n;omega,running h a e,k]
    have d := alignedAt t p n 0
    rw [Int.natCast_zero,Int.sub_zero,Nat.add_zero] at d
    dsimp only
    rw [d]
    unfold site ray at *
    omega
  rw [ride h a k (by omega)]
  dsimp only
  unfold site
  omega

theorem join (b : Clear x t F) (h : Head.Front x (-951) t p c)
    (k : cursor x t=site t (Head.front p))
    (a : Alarm x t (cursor x t) p w i) (e : ray w+i=F) (l : date t w<s) :
    (reader x s).1=(pilot x s).1 := by
  rw [ride h a k l,e,b.later _ (by unfold date at l;omega)]

theorem verdict (b : Clear x t F) (h : Head.Front x (-951) t p c)
    (k : cursor x t=site t (Head.front p))
    (a : Alarm x t (cursor x t) p w i) (l : ray w+i≤F) :
    Contact x ↔ ray w+i=F := by
  constructor
  · rintro ⟨s,v,e⟩
    exact Nat.le_antisymm l (Nat.le_of_not_gt fun u => (Int.ne_of_lt (apart b h k a u v)) e.symm)
  exact fun e => ⟨date t w+1,by omega,join b h k a e (by omega)⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join
