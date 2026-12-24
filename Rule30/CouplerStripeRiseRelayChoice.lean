import Rule30.CouplerStripeRiseRelayVisit
import Rule30.CouplerStripeRiseRelayMarker

/-! The alternating raw gates also select an actual far scan.
When the first pin is low, the computed XOR at the second pin
decides whether to scan the second pin or go strictly deeper. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Choice (x : Row) (m : Nat) (i : Int) (e : Nat) (u z b : Bool) (n : Nat) : Prop where
  first : Visit x (beat m e b n) i ↔ u≠b
  second : Visit x (beat m e b n) (i-1) ↔ u=b ∧ z≠u
  past : (∃j,j<i-1 ∧ Visit x (beat m e b n) j) ↔ u=b ∧ z=u

variable {x : Row} {m n e t : Nat} {i : Int} {u z b : Bool}

theorem scan (p : Pins x i e u z) (h : Setup m i e) (l : 0<m) (g : Pivot.Edge x)
    (b : Bool) (n : Nat) : ∃j,Visit x (beat m e b n) j := by
  obtain ⟨f,d⟩ := date h l b n
  obtain ⟨j,q⟩ := visit (ready p h g) f
  obtain ⟨k,a,v,y,rfl⟩ := q
  have o : Switch.Register.Shared 0 (right x (beat m e b n)) (Depth.base true) := by
    rw [←d,Switch.Register.add]
    exact Pivot.east (shifted (ready p h g) (clock m b n-1)).state
  obtain ⟨r,y'⟩ := g
  have w' : Depth.Scan (right x (beat m e b n)) true k a := by
    rw [←d,Switch.Register.add]
    exact y.scan
  have beacon : Flow.Beacon x 31 := by
    intro t
    rw [p.head.after _ 31 (by have := h.rank.depth;omega),←Switch.Register.add]
    exact Flow.beacon true _
  exact ⟨_,k,a,v,⟨w',(Flow.initial ..).trans (Depth.corrected w' o (Or.inl (by omega))),
    Flow.live beacon (by have := Flow.negative k;omega) y' _⟩,rfl⟩

theorem choice (p : Pins x i e u z) (h : Setup m i e) (l : 0<m)
    (g : Pivot.Edge x) (b : Bool) (n : Nat) : Choice x m i e u z b n := by
  obtain ⟨j,v⟩ := scan p h l g b n
  have d (a : Int) : Visit x (beat m e b n) a ↔ First (right x (beat m e b n)) a :=
    ⟨Visit.first,fun q => by rwa [←v.first.unique q]⟩
  have f := (d i).trans (first p h b n)
  have y := (d (i-1)).trans (second p h b n)
  refine ⟨f,y,?_⟩
  constructor
  · rintro ⟨a,w,q⟩
    have q' : u=b := by
      by_cases l : u=b
      · exact l
      have := q.unique (f.mpr l)
      omega
    refine ⟨q',?_⟩
    by_cases r : z=u
    · exact r
    have := q.unique (y.mpr ⟨q',r⟩)
    omega
  rintro ⟨r,d'⟩
  have k := v.first
  have e' : j≤i := by
    by_cases w : i<j
    · have t := clear p h b n j w k.neg
      rw [k.bit] at t
      contradiction
    omega
  have a : j≠i := fun l => (f.mp (by rwa [←l])) r
  have b' : j≠i-1 := fun l => (y.mp (by rwa [←l])).2 d'
  exact ⟨_,by omega,v⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay
