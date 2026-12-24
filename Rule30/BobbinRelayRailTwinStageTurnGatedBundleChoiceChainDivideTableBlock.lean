import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainDivideTable

/-!
The selected branch writes an arbitrary unary payload in the rear
and independently adds a programmed amount to the unbounded front.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Divide

namespace Table

variable {n B i j d z k a : Nat} {f : Tape → Tape}

theorem join (n : Nat) (f : Tape → Tape) (l u : List Nat) :
    pack n f (l++u)=pack (n+width l) (pack n f l) u ∧
    width (l++u)=width l+width u ∧ cost (l++u)=cost l+cost u := by
  induction l generalizing n f with
  | nil =>
    simp only [List.nil_append,width,cost,Nat.zero_add,Nat.add_zero]
    refine ⟨?_,?_,?_⟩ <;> first | rfl | trivial
  | cons d l ih =>
    obtain ⟨e,v,w⟩ := ih (n+span (d+1)) (put d n f)
    rw [List.cons_append,width,width,cost,cost,v,w,←Nat.add_assoc n,
      ←Nat.add_assoc (span (d+1)),←Nat.add_assoc (gain d)]
    exact ⟨e,rfl,rfl⟩

theorem earn (g : Nat) (p : Supports f n B i 0) :
    Supports (pack n f (List.replicate g 0))
      (n+width (List.replicate g 0)) (B+cost (List.replicate g 0)) (i+g) 0 := by
  induction g generalizing n f B i with
  | zero => exact p
  | succ g ih =>
    rw [List.replicate_succ,width,cost,←Nat.add_assoc n,←Nat.add_assoc B,
      show i+(g+1)=i+1+g by omega]
    exact ih (hit p 0)

def block (g y : Nat) := List.replicate g 0 ++ [y]

theorem applyBlock (p : Supports f n B i 0) (j g : Nat) (l : List Nat) :
    let w := block g (j+l.length) ++ l
    Supports (pack n f w) (n+width w) (B+cost w+1) (i+g) j := by
  obtain ⟨e,v,c⟩ := join n f (List.replicate g 0) ((j+l.length)::l)
  dsimp only [block]
  rw [List.append_assoc,List.cons_append,List.nil_append,e,v,c,
    ←Nat.add_assoc n,←Nat.add_assoc B,width,cost,←Nat.add_assoc (n+_),
    ←Nat.add_assoc (B+_)]
  exact settle (passage l (hit (earn g p) (j+l.length)))

def blocks (g y : Nat → Nat) : Nat → List Nat
  | 0 => block (g 0) (y 0)
  | d+1 =>
    let l := blocks g y d
    block (g (d+1)) (y (d+1)+l.length) ++ l

def index (g : Nat → Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | d+1,z => if z=d+1 then 0 else index g d z+(g (d+1)+1)

theorem entered (g y : Nat → Nat) (h : z≤d) (p : Supports f n B i (index g d z)) :
    let w := blocks g y d
    Supports (pack n f w) (n+width w) (B+cost w+1) (i+g z) (y z) := by
  induction d generalizing n f B with
  | zero =>
    have t : z=0 := by omega
    subst z
    have e := applyBlock p (y 0) (g 0) []
    simpa only [List.append_nil] using e
  | succ d ih =>
    by_cases t : z=d+1
    · subst z
      rw [index,if_pos rfl] at p
      exact applyBlock p (y (d+1)) (g (d+1)) (blocks g y d)
    let x := block (g (d+1)) (y (d+1)+(blocks g y d).length)
    rw [index,if_neg t] at p
    have u : x.length=g (d+1)+1 := by simp [x,block]
    have q := passage (j:=index g d z) x (f:=f) (n:=n) (B:=B) (i:=i) (by rw [u];exact p)
    obtain ⟨e,v,c⟩ := join n f x (blocks g y d)
    dsimp only [blocks]
    rw [e,v,c,←Nat.add_assoc n,←Nat.add_assoc B]
    exact ih (by omega) q

/-- Each digit chooses an initial slot. At its slot the active rear hits zero,
then adds the prescribed amount and restores a new rear count. -/
def program (g y : Nat → Nat) (d : Nat) :=
  lookup (index g d) d ++ blocks g y d

theorem selected (g y : Nat → Nat) (h : z≤d) (p : Supports f n B i (d-z)) :
    let w := program g y d
    Supports (pack n f w) (n+width w) (B+cost w+2) (i+g z) (y z) := by
  have q := entered g y h (load p h (index g d))
  obtain ⟨e,v,c⟩ := join n f (lookup (index g d) d) (blocks g y d)
  dsimp only [program]
  rw [e,v,c,←Nat.add_assoc n,
    show B+(cost (lookup (index g d) d)+cost (blocks g y d))+2=
      B+cost (lookup (index g d) d)+1+cost (blocks g y d)+1 by omega]
  exact q

end Table

end Divide

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
