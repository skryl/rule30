import Rule30.CouplerStripeSelectBankVoteBounceOverlap

/-! At most two flags can exist at once, uniformly
over the entire allowed western input. On the fixed high seed
the stronger bound of one holds at every tick. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Bounce
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {x : Row} {s t : Nat} {i j k : Int}

theorem bound (h : Pivot.Enabled x) (a : Flag x t i) (b : Flag x t j) (c : Flag x t k)
    (l : i<j) (u : j<k) : False := by
  obtain ⟨p,f,w⟩ := active a
  obtain ⟨q,g,y⟩ := active b
  obtain ⟨r,m,z⟩ := active c
  have := (split h f g (by omega)).2
  have := (split h g m (by omega)).1
  omega

theorem young (h : Active (Depth.base true) s t) : t<s+s := by
  obtain ⟨m,rfl⟩ := (exactLaunch Pivot.original _).mp h.1
  obtain ⟨w,a,g⟩ := Rise.existsAt m
  have z := (Rise.lifted g (Rise.original w 0)).scan
  have p := (Track.alive Pivot.original h.2.2.1 z).mp h.2.2
  have v : w+11≤Rise.pulse m := Rise.budget g.2
  omega

theorem unique (a : Flag (Depth.base true) t i) (b : Flag (Depth.base true) t j) : i=j := by
  obtain ⟨p,f,w⟩ := active a
  obtain ⟨q,g,y⟩ := active b
  by_cases l : p<q
  · have := (split Pivot.original f g l).1
    have := young f
    omega
  by_cases u : q<p
  · have := (split Pivot.original g f u).1
    have := young g
    omega
  omega

end Rule30.WriteChain.Select.Bank.Vote.Bounce
