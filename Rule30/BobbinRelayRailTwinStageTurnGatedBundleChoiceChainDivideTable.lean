import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainDivideShared

/-!
Program a finite sequence of live reload presets. A rear digit selects
a table entry and writes that entry back to the same rear register.
All branch lengths are fixed before the input is supplied.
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

def width : List Nat → Nat
  | [] => 0
  | d::l => span (d+1)+width l

def cost : List Nat → Nat
  | [] => 0
  | d::l => gain d+cost l

def put (d n : Nat) (f : Tape → Tape) (s : Tape) :=
  Double.prepare (steps (f (seed (d+1))) 28) (n+span (d+1)) (phase d) s

def pack (n : Nat) (f : Tape → Tape) : List Nat → Tape → Tape
  | [],s => f s
  | d::l,s => pack (n+span (d+1)) (put d n f) l s

theorem cross (p : Supports f n B i j) (d : Nat) :
    Supports (put d n f) (n+span (d+1)) (B+gain d) (credit i j) (reload d j) :=
  fun s => transition (p (seed (d+1))) s

theorem pass (p : Supports f n B i (j+1)) (d : Nat) :
    Supports (put d n f) (n+span (d+1)) (B+gain d) i j := by
  simpa only [credit,reload,show (j+1==0)=false by simp,Bool.toNat_false,Nat.add_zero,
      if_neg (show j+1≠0 by omega),Nat.add_sub_cancel] using cross p d

theorem hit (p : Supports f n B i 0) (d : Nat) :
    Supports (put d n f) (n+span (d+1)) (B+gain d) (i+1) d := cross p d

theorem passage (l : List Nat) (p : Supports f n B i (j+l.length)) :
    Supports (pack n f l) (n+width l) (B+cost l) i j := by
  induction l generalizing f n B with
  | nil => exact p
  | cons d l ih =>
    rw [List.length_cons,←Nat.add_assoc] at p
    rw [width,cost,←Nat.add_assoc,←Nat.add_assoc]
    exact ih (pass p d)

theorem settle (p : Supports f n B (i+1) j) :
    Supports f n (B+1) i j := by
  intro s
  rw [show B+1+i=B+(i+1) by omega]
  exact p s

def lookup (a : Nat → Nat) : Nat → List Nat
  | 0 => [a 0]
  | d+1 => (a (d+1)+(d+1)) :: lookup a d

theorem size (a : Nat → Nat) (d : Nat) : (lookup a d).length=d+1 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [lookup,List.length_cons,ih]

theorem load (p : Supports f n B i (d-z)) (h : z≤d) (a : Nat → Nat) :
    Supports (pack n f (lookup a d)) (n+width (lookup a d)) (B+cost (lookup a d)+1) i (a z) := by
  induction d generalizing f n B with
  | zero =>
    have t : z=0 := by omega
    subst z
    exact settle (hit p (a 0))
  | succ d ih =>
    rw [lookup,width,cost,←Nat.add_assoc n,←Nat.add_assoc B]
    by_cases t : z=d+1
    · subst z
      rw [Nat.sub_self] at p
      have q := hit p (a (d+1)+(d+1))
      exact settle (passage (lookup a d) (by rw [size];exact q))
    rw [show d+1-z=d-z+1 by omega] at p
    exact ih (pass p _) (by omega)

end Table

end Divide

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
