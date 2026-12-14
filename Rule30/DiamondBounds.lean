import Rule30.DiamondCore

/-!
The certificates retain a prefix of the row independently of every
unknown continuation on its right. During the first 48 ticks the two
input differences disperse, then occupy exactly two single sites again.
-/
namespace Rule30.Diamond.Cert
open Packet Plan.Packed Stride
open Forward.Cert (edit)
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

def block (e d : Data) (c : Bool) :=
  join 1 436 (packet e) (join 1 436 (packet d) (state c))

def result (e : Data) (c : Bool) := join 1 436 (packet e) (state c)

def schedule (n : Nat) (k : Nat) :=
  List.replicate n true ++ List.replicate k false

def n48 (c : Bool) := if c then 880 else 879

def n110 (c v : Bool) := if c then 795 else if v then 790 else 794

def snap (e d : Data) (c : Bool) := evolve (block e d c) 48

def command (c u v : Bool) : Data := (u,v ^^ (!c))

def panel (e : Data) (c u v : Bool) := snap e (command c u v) c

def later (e : Data) (c u v : Bool) (t : Nat) := evolve (panel e c u v) t

theorem times :
    elapsed (schedule 15 2)=47 ∧ elapsed (schedule 16 0)=48 ∧
    elapsed (schedule 20 1)=61 ∧ elapsed (schedule 20 2)=62 ∧
    elapsed (schedule 59 1)=178 := by decide +kernel

local instance (p : Data → Prop) [∀ d, Decidable (p d)] :
    Decidable (∀ d, p d) :=
  decidable_of_iff (∀ a b : Bool, p (a,b))
    ⟨fun h d => h d.1 d.2, fun h a b => h (a,b)⟩

theorem prior (e d : Data) (c : Bool) :
    let v := evolve (block e d c) 47
    checkSteps v 879 948 (block e d c) (schedule 15 2) = true ∧
    v.testBit 783=(!d.1) ∧ v.testBit 871=(!d.2) ∧
    v.testBit 872=c ∧ v.testBit 873=false := by decide +revert +kernel

theorem first (e d : Data) (c : Bool) :
    checkSteps (snap e d c) (n48 c) 948 (block e d c) (schedule 16 0)=true ∧
    (snap e d c).testBit 783=d.1 ∧
    (snap e d c).testBit 871=updated c d.2 := by decide +revert +kernel

theorem change (e d : Data) (c u v : Bool) :
    agree (n48 c) (edit (edit (snap e d c) 783 u) 871 v) (panel e c u v)=true := by
  decide +revert +kernel

theorem second (e : Data) (c u v : Bool) :
    checkSteps (later e c u v 61) 790 (n48 c) (panel e c u v) (schedule 20 1)=true ∧
    (later e c u v 61).testBit 783=rewrite c u v ∧
    checkSteps (later e c u v 62) (n110 c v) (n48 c) (panel e c u v)
      (schedule 20 2)=true ∧
    (later e c u v 62).testBit 783=(!(rewrite c u v)) := by
  decide +revert +kernel

theorem finish (e : Data) (c u v z : Bool) :
    checkSteps (result e (route c u z)) 512 (n110 c v)
      (edit (later e c u v 62) 783 z) (schedule 59 1)=true := by
  decide +revert +kernel

end Rule30.Diamond.Cert
