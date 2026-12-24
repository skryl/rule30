import Rule30.CouplerStripeRiseOffsetAlarm

/-! A positive alarm absent from one unbounded reader must reach
at least as far west as every marker on the firing input, even the
markers reached before the alarm. A single sufficiently deep visit
on each row already transfers any shallower alarm. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x y : Row} {r i j : Int} {s u t h w : Nat} {A : Test}

theorem localPhase (p : Pivot.Enabled x) (q : Pivot.Enabled y)
    (l : 0<s) (m : 0<u) (g : Pass x s r) (e : Pass y u r) :
    ∃a : Nat,Shared r x (frame y a) := by
  obtain ⟨b,f⟩ := rewindAt p l g
  have d := (cut q m).mp e
  refine ⟨u+b,?_⟩
  rw [←add]
  exact fun z k => (f z k).trans (d.after (tick b) z k).symm

theorem transferBox {a : Nat} (e : Shared (j-↑t-↑h+1) x (frame y a))
    (f : A (j-↑t) (t%131072) h w (Box x t j h w)) : Fired A y := by
  have same : Box x t j h w=Box y (tick a+t) (j+↑(tick a)) h w := by
    funext d v
    have l := d.isLt
    rw [Box,Box,Nat.add_assoc,show j+↑(tick a)+↑v.val=j+↑v.val+↑(tick a) by omega]
    exact physical e _ _ (by omega)
  refine ⟨tick a+t,j+↑(tick a),h,w,?_⟩
  rw [←same,show j+↑(tick a)-↑(tick a+t:Nat)=j-↑t by omega,
    show (tick a+t)%131072=t%131072 from Nat.mul_add_mod_self_left 131072 _ _]
  exact f

theorem ceiling (p : Pivot.Enabled x) (q : Pivot.Enabled y)
    (f : A (j-↑t) (t%131072) h w (Box x t j h w))
    (d : ¬Fired A y) (g : Wide y) (c : Track.Clock x s) (z : Visit x s i) :
    j-↑t-↑h+1≤i := by
  obtain ⟨n,l,b⟩ := (Track.exactClock p _).mp c
  subst s
  obtain ⟨k,v,m,a,o⟩ := g (j-↑t-↑h+1)
  obtain ⟨u,e,yu⟩ := (Track.exactClock q _).mp m
  subst k
  by_cases w : i<j-↑t-↑h+1
  · obtain ⟨t',phase⟩ := localPhase (r:=j-↑t-↑h+1) p q l e ⟨i,z,w⟩ ⟨v,a,o⟩
    exact False.elim (d (transferBox phase f))
  omega

theorem blocked (p : Pivot.Enabled x) (q : Pivot.Enabled y)
    (f : Fired A x) (d : ¬Fired A y) (g : Wide y) :
    ∃r : Int,∀s i,Track.Clock x s → Visit x s i → r≤i := by
  obtain ⟨t,j,h,w,a⟩ := f
  exact ⟨_,fun _ _ c z => ceiling p q a d g c z⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
