import Rule30.HiddenTileHollyTogglePin

/-! A fixed permutation selects a pair by the waiting bits. For each
pair one key can preserve, negate, force low, or force high. The same
exit permutation restores the shifted queue in all cases. -/
namespace Rule30.HiddenTile.Holly.Home.Toggle
open Hub (shift)
abbrev Op := Value → Bool
abbrev Pair := Fin 4

def group (i : Value) : Pair := ⟨i.val%4,Nat.mod_lt _ (by decide)⟩
def index (q : Pair) (b : Bool) : Value := if b then ⟨q.val,by omega⟩ else ⟨q.val+4,by omega⟩
def pair (q : Pair) (b : Bool) : Value := [4,5,6,3,0,1,7,2][2*q.val+b.toNat]!
def before := decode 189 0x32e8ea34f87b7cfb614f7db978a690b11d273b8a3ba42f0e882090d859937b
def afterGate := decode 189 0x1fc83f32a7fe5f3387f9ab9e144de913e97011b872c4a5fd5edf18eb33b
def patch (q : Pair) (l h : Bool) :=
  key (pair q (!l && !h)) (pair q l) (l==h)
def one (o : Op) (q : Pair) := patch q (o (index q false)) (o (index q true))
def beforeGate (o : Op) := before++one o 0++one o 1++one o 2++one o 3
def routeIn (o : Op) (i : Value) := pair (group i) (o i)
def next (o : Op) (i : Value) := shift i (o i)

set_option maxRecDepth 9000
set_option maxHeartbeats 8000000

theorem pref : cost before=189 := by decide +kernel
theorem afterCost : cost afterGate=189 := by decide +kernel
theorem prefAct (i : Value) :
    apply before (entry (arrive (label i)))=entry (pair (group i) (Hub.first i)) := by
  decide +revert +kernel

theorem oneCost (o : Op) (q : Pair) : cost (one o q)=99 := key.cost _ _ _

theorem beforeCost (o : Op) : cost (beforeGate o)=585 := by
  simp only [beforeGate,cost.add,oneCost,pref]

theorem block (q a : Pair) (v l h : Bool) :
    mix (pair q (!l && !h)) (pair q l) (l==h) (pair a v)=
      pair a (if a=q then (if v then h else l) else v) := by decide +revert +kernel

theorem actOne (o : Op) (q a : Pair) (v : Bool) :
    apply (one o q) (entry (pair a v))=
      entry (pair a (if a=q then o (index q v) else v)) := by
  rw [one,patch,key.act,block]
  cases v <;> rfl

theorem together (o : Op) (q : Pair) (v : Bool) :
    apply (beforeGate o) (entry (arrive (label (index q v))))=
      entry (routeIn o (index q v)) := by
  have z : group (index q v)=q ∧ Hub.first (index q v)=v := by decide +revert +kernel
  rw [beforeGate,apply.add,apply.add,apply.add,apply.add,prefAct,z.1,z.2,
    actOne,actOne,actOne,actOne,routeIn,z.1]
  have d : q=0 ∨ q=1 ∨ q=2 ∨ q=3 := (by decide : ∀z : Pair,z=0 ∨ z=1 ∨ z=2 ∨ z=3) q
  rcases d with rfl|rfl|rfl|rfl <;> simp

theorem beforeAction (o : Op) (i : Value) :
    apply (beforeGate o) (entry (arrive (label i)))=entry (routeIn o i) := by
  have e : index (group i) (Hub.first i)=i := by decide +revert +kernel
  have h := together o (group i) (Hub.first i)
  rwa [e] at h

theorem atPin (o : Op) (i : Value) : native (routeIn o i)=o i :=
  (by decide : ∀q : Pair,∀v : Bool,native (pair q v)=v) _ _

theorem exit (i : Value) (b v : Bool) :
    apply afterGate (entry (target (pair (group i) b) v))=entry (shift i v) := by
  decide +revert +kernel

theorem afterAction (o : Op) (i : Value) (v : Bool) :
    apply afterGate (entry (target (routeIn o i) v))=entry (shift i v) :=
  exit i (o i) v

end Rule30.HiddenTile.Holly.Home.Toggle
