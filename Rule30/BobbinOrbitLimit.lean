import Rule30.BobbinOrbitReturn

/-!
This stationary receiver is insensitive to everything east of
5535 at a contact. The stored remote Y words survive on genuine
Rule 30 rays, but cannot supply independent future choices here.
-/
namespace Rule30.ForwardLoom.Bobbin.Orbit
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 420000

def Preserves (k : Nat) (b : Bool) (x : Row) :=
  ∀ i : Int, i≤5535 → x i=branchRow k b i

variable {k : Nat} {b : Bool} {x : Row}

theorem Preserves.reset (h : Preserves k b x) :
    Station.Ready (run x 5525) repeatN 1 (next false (Tag.first (!b))) := by
  have a := Tag.returnTo (held k) (!b)
  rw [←route] at a
  have e (i : Int) (l : i≤10) : run x 5525 i=run (branchRow k b) 5525 i :=
    light_cone (fun j _ u => h j (by omega))
  constructor
  · intro j l
    rw [e j (by omega)]
    exact a.base j l
  intro j hj
  have w : width (entry (next false (Tag.first (!b))))≤11 :=
    (by decide : ∀ z : Value,width (entry z)≤11) _
  rw [e _ (by omega)]
  exact a.word j hj

theorem Preserves.alarm (h : Preserves k b x) (t : Nat) :
    detector.fires (run x t) ↔ detector.fires (run (branchRow k b) t) := by
  by_cases e : t<5525
  · have v (j : Fin detector.pattern.length) :
        run x t (detector.start+↑j.val)=run (branchRow k b) t (detector.start+↑j.val) := by
      have g := j.isLt
      simp only [detector,List.length_ofFn] at g
      have z : detector.start= -18929 := rfl
      exact light_cone (fun r _ l => h r (by rw [z] at l;omega))
    simp only [Detector.fires,v]
  have a := Tag.returnTo (held k) (!b)
  rw [←route] at a
  rw [show t=5525+(t-5525) by omega,run_add,run_add (branchRow k b) 5525,
    h.reset.spatial,a.spatial]

theorem Preserves.raw (h : Preserves k b x) (j : Nat) :
    read x j=read (branchRow k b) j ∧ issue x j=issue (branchRow k b) j := by
  cases j with
  | zero =>
    have e (t : Nat) (lt : t≤305) (i : Int) (l : i≤2438) :
        run x t i=run (branchRow k b) t i :=
      light_cone (fun r _ u => h r (by omega))
    simp only [read,issue,glyph,printout,stamp,Nat.mul_zero,Nat.zero_add]
    simp only [e 301 (by decide) 2438 (by decide),e 301 (by decide) 2427 (by decide),
      e 301 (by decide) 2424 (by decide),e 301 (by decide) 2423 (by decide),
      e 301 (by decide) 2437 (by decide),e 305 (by decide) 2426 (by decide),
      e 305 (by decide) 2427 (by decide),e 305 (by decide) 2428 (by decide),
      e 305 (by decide) 2429 (by decide),e 305 (by decide) 2430 (by decide),and_self]
  | succ j =>
    have a := Tag.returnTo (held k) (!b)
    rw [←route] at a
    have g := display (h.reset.after j).round
    have u := display (a.after j).round
    simp only [Display,orbit,←run_add] at g u
    have e (i : Nat) : stamp (j+1)+i=5525+period*j+64012+i := by
      unfold stamp period
      omega
    rw [read,read,issue,issue,e,e]
    exact ⟨g.1.trans u.1.symm,g.2.trans u.2.symm⟩

theorem protectedTail (k : Nat) (b : Bool) (x : Row)
    (h : ∀ i : Int, (∀ j<k, i<address j (visit k) ∨ address j (visit k)+4<i) →
      x i=branchRow k b i) :
    (∀ t,detector.fires (run x t) ↔ b=true ∧ ∃r,t=76027+period*r) ∧
    ∀ j,read x j=read (branchRow k b) j ∧ issue x j=issue (branchRow k b) j := by
  have q : Preserves k b x := by
    intro i iLow
    apply h
    intro j hj
    have := east hj
    omega
  exact ⟨fun t => (q.alarm t).trans ((response k b).2.2 t),q.raw⟩

end Rule30.ForwardLoom.Bobbin.Orbit
