import Rule30.BobbinRelayRailTwentyThreeStrikeMotion

/-! Every operand is seen exactly once by the same moving reader. A modulo-46 clock recovers the initial digit. The clock plays no part in steering or in the physical writes. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {a : Data} {i t k : Nat}

def bit (x : Row) (t : Nat) :=
  (decode (localView (Rule30.run x t) (walk x t).1)).1 ^^ decide (23≤t%46)

structure Visit (k : Nat) (a : Data) (i t : Nat) : Prop where
  contact : Contact (active k a) a i t
  atPin : onLane (active k a) i t
  hit : reads (active k a) t=true
  value : bit (active k a) t=a i
  prior : ∀u<t,reads (active k a) u=true → ∃j<i,Contact (active k a) a j u

theorem answer (e : onLane (active k a) i t) (q : Contact (active k a) a i t) :
    reads (active k a) t=true ∧ bit (active k a) t=a i := by
  obtain ⟨h,v,_⟩ := q.signal (same k a)
  rw [openEar e,bit,inspect e,v,Watch.state]
  refine ⟨h,?_⟩
  dsimp only [phase]
  have g : ((t/23)%2==1)=decide (23≤t%46) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq]
    omega
  rw [g]
  exact (show ∀a b : Bool,((a ^^ b) ^^ b)=a by decide) _ _

theorem Contact.visit (q : Contact (active k a) a i t) : Visit k a i t := by
  induction i generalizing t with
  | zero =>
    have g := (q.signal (same k a)).2.2
    have v : onLane (active k a) 0 0 := by rfl
    obtain ⟨e,f⟩ := travel v (t:=t) (fun r _ l => g r l) (by omega)
    have b := answer e q
    exact ⟨q,e,b.1,b.2,fun r l s => False.elim (Bool.noConfusion ((f r (Nat.zero_le r) l).symm.trans s))⟩
  | succ i ih =>
    obtain ⟨u,_,_,p⟩ := first k a i
    have v := ih p
    obtain ⟨e,f⟩ := hop v.atPin v.hit
    have g := (q.signal (same k a)).2.2
    obtain ⟨w,z⟩ := travel e (t:=t) (fun r _ l => g r l) (p.spacing q)
    have b := answer w q
    refine ⟨q,w,b.1,b.2,?_⟩
    intro r l s
    rcases Nat.lt_trichotomy r u with d|d|d
    · obtain ⟨j,h,y⟩ := v.prior r d s
      exact ⟨j,Nat.lt_succ_of_lt h,y⟩
    · subst r;exact ⟨i,Nat.lt_succ_self _,p⟩
    by_cases j : r<u+186
    · exact False.elim (Bool.noConfusion ((f r d j).symm.trans s))
    exact False.elim (Bool.noConfusion ((z r (Nat.le_of_not_gt j) l).symm.trans s))

theorem live (k : Nat) (a : Data) (i : Nat) :
    ∃t,23*k+186*i<t ∧ t<Reset.limit k i ∧ Visit k a i t := by
  obtain ⟨t,l,u,q⟩ := first k a i
  exact ⟨t,l,u,q.visit⟩

theorem exactReads (k : Nat) (a : Data) (t : Nat) :
    reads (active k a) t=true ↔ ∃i,Visit k a i t := by
  constructor
  · intro h
    obtain ⟨u,l,_,q⟩ := live k a (t+1)
    obtain ⟨i,_,g⟩ := q.prior t (by omega) h
    exact ⟨i,g.visit⟩
  rintro ⟨_,e⟩
  exact e.hit

theorem passive (a : Data) (t : Nat) : reads (idle a) t=false := by
  have v : onLane (idle a) 0 0 := by rfl
  exact (travel v (t:=t+1) (fun r _ _ => silent a 0 r) (by omega)).2 t (by omega) (by omega)

theorem mark (k : Nat) (a : Data) :
    (∃t,reads (active k a) t=true ∧ bit (active k a) t=true) ↔ ∃i,a i=true := by
  constructor
  · rintro ⟨t,h,v⟩
    obtain ⟨i,q⟩ := (exactReads k a t).mp h
    exact ⟨i,q.value.symm.trans v⟩
  rintro ⟨i,h⟩
  obtain ⟨t,_,_,q⟩ := live k a i
  exact ⟨t,q.hit,q.value.trans h⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
