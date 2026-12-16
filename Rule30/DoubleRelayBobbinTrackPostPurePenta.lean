import Rule30.DoubleRelayBobbinTrackPostPureLimit
import Rule30.PentaPulseRead

/-! The two initial X values of Dudenhefner's example suffice.
Even replacing a post's terminal state entirely by the homogeneous
control, and requesting only the generated bit at site 164, cannot
give arbitrarily deep flights for both Penta report streams. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Pure
open TrackChime.Courier
open HiddenTile.Fir (view)
set_option Elab.async false

theorem receipt {n : Nat} {x : Row} {t k : Nat} {b : Bool}
    (l : 0<k) (g : Band n x t k b) :
    run x (t+period n*k) 164=b := by
  obtain ⟨y,d,e⟩ := g
  have z := (window (d.send k l)).2.2.2.2
  rw [trip,view] at z
  have a : run (dock x t k) (period n*k) (-↑k+4) = b := by
    refine Eq.trans (light_cone ?_) z
    intro i h _
    apply e
    rw [Nat.add_mul,Nat.one_mul]
    omega
  rw [dock,HiddenTile.Fir.view_run,view,←run_add,show (160:Int)+↑k+(-↑k+4)=164 by omega] at a
  exact a

/-- A cofinal family of actual Penta reads may choose arbitrary
late command numbers, physical dates, hop counts, and a row of its
own, subject to the stated depth requirement. -/
def Reports (n : Nat) (x : Row) (c : CTS.Program) (p : Two.CM.Table) (s : Two.CM.State) :=
  ∀M,∃j t k, M≤j ∧ M≤t ∧ t+M≤period n*k ∧ Band n x t k (Penta.Pulse.read c p s j)

variable {n : Nat} {x y : Row} {c d : CTS.Program} {p q : Two.CM.Table}
  {s v : Two.CM.State}

theorem Reports.on (g : Reports n x c p s) (h : Two.CM.Terminates p s) : Deep n x true := by
  obtain ⟨i,f⟩ := (Penta.Pulse.observe_permanent c p s).mpr h
  intro M
  obtain ⟨j,t,k,a,b,l,u⟩ := g (M+i)
  rw [f _ (by omega)] at u
  exact ⟨t,k,by omega,by omega,u⟩

theorem Reports.off (g : Reports n x c p s) (h : ¬Two.CM.Terminates p s) : Deep n x false := by
  intro M
  obtain ⟨j,t,k,_,b,l,u⟩ := g M
  have e : Penta.Pulse.read c p s j=false :=
    Bool.eq_false_iff.mpr (fun y => h ((Penta.Pulse.observe c p s).mp ⟨j,y⟩))
  rw [e] at u
  exact ⟨t,k,b,l,u⟩

theorem uniform (hx : Tail x) (hy : Tail y) (g : Reports n x c p s)
    (f : Reports n y d q v) : Two.CM.Terminates p s ↔ Two.CM.Terminates q v := by
  constructor
  · intro h;apply Classical.byContradiction
    exact fun a => conflict hy hx (f.off a) (g.on h)
  intro h;apply Classical.byContradiction
  exact fun a => conflict hx hy (g.off a) (f.on h)

theorem example3 (n : Nat) (c d : CTS.Program) (y₀ y₁ : Nat) :
    ¬∃x y,Tail x ∧ Tail y ∧ Reports n x c Two.CM.example3 ⟨0,0,y₀⟩ ∧
      Reports n y d Two.CM.example3 ⟨0,1,y₁⟩ := by
  rintro ⟨x,y,hx,hy,g,f⟩
  have e := uniform hx hy g f
  rw [Two.CM.example3_result,Two.CM.example3_result] at e
  omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Pure
