import Rule30.CouplerStripeSelectBankRelaySend
import Rule30.CouplerStripeSelectBankRelayFlight
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRailTower

/-! At every two compatible ranks, each settled sending
event admits arbitrarily late families of contacts. An unbounded
sequence of compatible ranks exists on the same orbit. -/
namespace Rule30.WriteChain.Select.Bank.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet (Source)
open Strip.Head.Train.Compare.Order.Bridge.Bank

def Families (x : Row) (i j p h d : Nat) :=
  j=i+2*d+2 ∧ ∃s,
    (∀v,s+p≤v → ∃w,v≤w ∧ w≤v+p ∧ mode x i w=true) ∧
    ∀w,s+p≤w → mode x i w=true → ∀t,s+h≤t → w+4≤t →
      ∃u,t≤u ∧ u<t+p+j ∧ ∃z m, Link x s i j p h w u d z m

variable {x : Row} {s i j p h u w v d : Nat} {q r z m : Bool}

theorem families (a : Rail.Pair x s i j p h) (b : p%2=0)
    (g : Source x s i p) (f : Source x s j h) (e : j=i+2*d+2) :
    Families x i j p h d := by
  refine ⟨e,s,?_,?_⟩
  · intro t l
    obtain ⟨w,c,y,z⟩ := found g (t:=t) (by omega) b
    refine ⟨w-1,by omega,by omega,marker.mpr ?_⟩
    rwa [Nat.sub_add_cancel (by omega)]
  intro w c k t l _
  obtain ⟨u,r,y,z,m,v⟩ := program a f l b d
  exact ⟨u,r,y,z,m,link g c k v⟩

variable {t n a b : Nat} {word : Nat → Bool}

theorem ranked (f : installed x t n word q) (l : Rail.compatible x t a b) :
    Families x (dest x t a) (dest x t b) (interval a) (interval b)
      (Rail.distance x t a b) := by
  let s := fromTime x t b+interval b+1
  have e := Rail.positions f l.1
  have u : fromTime x t b≤s := by unfold s;omega
  have z : Rail.Pair x s (dest x t a) (dest x t b) (interval a) (interval b) :=
    ⟨e.order,e.small,e.large,e.ratio,fun _ c => e.left _ (Nat.le_trans u c),
      fun _ c => e.right _ (Nat.le_trans u c)⟩
  have j : fromTime x t a+interval a+1≤s := by
    have c := Strip.Head.Train.Compare.Order.Bridge.Bank.settled (alignedRow f) (Nat.le_of_lt l.1)
    have y := Nat.le_of_dvd e.large e.ratio
    unfold interval s fromTime
    unfold interval
    omega
  exact families z (by unfold interval Strip.Head.Train.Compare.Order.Bridge.Bank.span;omega)
    ((Quartet.newEngine f a).source.later j) (Quartet.newEngine f b).source (Rail.spacing f l)

theorem growing (xs : List Gate.Op) (n : Nat) (w : Nat → Bool) (b : Bool) :
    let x := Select.Bank.seed xs n w b
    let t := date xs n
    ∃f : Nat → Nat, Rail.ladder x t f ∧ ∀r,
      Families x (dest x t (f r)) (dest x t (f (r+1)))
        (interval (f r)) (interval (f (r+1))) (Rail.distance x t (f r) (f (r+1))) := by
  have a := Select.Bank.loaded xs n w b
  obtain ⟨f,g⟩ := Rail.grades a
  exact ⟨f,g,fun r => ranked a (g r).2.1⟩

end Rule30.WriteChain.Select.Bank.Relay
