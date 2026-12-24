import Rule30.CouplerStripeSelectBankVoteEastIndexLiteral

/-! Every sufficiently late selected sender on every
binary input supports a priority comparison of any prescribed
finite length. All test words use one reference and one time. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Index
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required

structure Operation (x z : Row) (j i n : Nat) (p : Point) : Prop where
  current : Route.At x j i p
  blank : Bridge.Reference z x p (p.tick*4) (2*n)
  law : ∀y,Shared (Depth.slot p.slot+1) y x → ∀k,k≤2*n → Bridge.Diff y z j p k →
    Route.Archive x y j i ∧ Route.Next y j p (target p k) ∧
      Route.At y j (i+1) (target p k)
  free : ∀w c,∃y,Patch x y p.slot (2*n+3) ∧
    Run x y j i n p w (Bridge.output z j p) (priority w (Bridge.output z j p) (2*n)) c
  each : ∀k,k≤2*n → ∀c,∃w y,Patch x y p.slot (2*n+3) ∧
    Run x y j i n p w (Bridge.output z j p) k c
  terminal : ∀c,∃y,Patch x y p.slot (2*n+3) ∧
    Route.At y j (i+1) (target p (2*n)) ∧ Full y p n ∧
    Bridge.output y j (target p (2*n)) 0=(!c)

variable {x : Row} {j i n : Nat} {p : Point}

theorem operation (h : Seed x j) (a : Route.At x j i p) (l : Strip.cutoff (2*n+1)≤i) :
    ∃z,Operation x z j i n p := by
  obtain ⟨z,_,f⟩ := Bridge.reference x p (p.tick*4) (2*n)
  let r := Bridge.output z j p
  have free (w : Nat → Bool) (c : Bool) :
      ∃y,Patch x y p.slot (2*n+3) ∧ Run x y j i n p w r (priority w r (2*n)) c := by
    obtain ⟨y,g,b⟩ := load x j p w r n c
    exact ⟨y,g,execute h a l f g b (winner ..)⟩
  refine ⟨z,a,f,fun y u _ b d => decode h a u l f b d,free,?_,?_⟩
  · intro k v c
    obtain ⟨w,e⟩ := all r v
    obtain ⟨y,g,b⟩ := free w c
    rw [e] at b
    exact ⟨w,y,g,b⟩
  intro c
  obtain ⟨y,g,b⟩ := free r c
  have e : Match r r (2*n) := fun _ _ => rfl
  rw [(equal b.priority).mpr e] at b
  exact ⟨y,g,b.accepted,b.equal.mpr e,b.reads e⟩

theorem binary (w : List Bool) (n i : Nat) (l : Strip.cutoff (2*n+1)≤i) :
    ∃p z,Operation (encode w) z (w.length+32) i n p := by
  obtain ⟨p,a⟩ := Route.every (East.word w) i
  obtain ⟨z,v⟩ := operation (East.word w) a l
  exact ⟨p,z,v⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Index
