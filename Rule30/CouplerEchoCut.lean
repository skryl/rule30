import Rule30.CouplerEchoVeto
import Rule30.CouplerNandCut

/-! One diagnostic veto covers all four inputs. Clamp site 8 to
zero at T+43 and keep the rest of the physical history unchanged
until that edit. The entire earlier column enters the test. -/
namespace Rule30.Coupler.Echo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal (Lower lay lower upper trace Off Locked)
open Ruler (frame)
open DoubleTape (Returns)
open Copper
open Equal (pin roof position topPosition strict west)
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)
open QueueVeto.Contact (Onset)

variable (q : Loop.Setup) (a b : Bool)

def copy := Nand.cut (run (start q a b) (Loop.span q+43)) 0

def testRun (t : Nat) : Row :=
  if t<Loop.span q+43 then run (start q a b) t
  else run (copy q a b) (t-(Loop.span q+43))

def lowGroup (s : Nat) :=
  testRun q a b s 0=true ∧ ∀j<3, testRun q a b (s+1+j) 0=false

def lowAlarm (t : Nat) := 36≤t ∧ lowGroup q a b (t-36) ∧ lowGroup q a b (t-3)

theorem carrier :
    let x := start q a b
    let T := Loop.span q
    run x (T+43) 8=run x (T+2) 29 ∧ run x (T+43) 8=(!(a && b)) := by
  have e : run (start q a b) (Loop.span q+43) 8=(!(a && b)) := by
    rw [launched _ _ _ _ _ (by decide)]
    exact (ready a b q.k).veto.1
  exact ⟨e.trans (wire q a b).2.2.symm,e⟩

theorem clamp :
    let x := start q a b
    let D := Loop.span q+43
    testRun q a b D 8=false ∧
    (∀i, i≠8 → testRun q a b D i=run x D i) ∧
    (∀t<D, testRun q a b t=run x t) ∧ (∀u, testRun q a b (D+u)=run (copy q a b) u) := by
  dsimp only
  rw [testRun,if_neg (by omega),Nat.sub_self,run]
  refine ⟨(Nand.cut_at _ _).1,(Nand.cut_at (run (start q a b) (Loop.span q+43)) 0).2,?_,?_⟩
  · intro t e
    rw [testRun,if_pos e]
  intro u
  rw [testRun,if_neg (by omega),Nat.add_sub_cancel_left]

private theorem earlierZero (t : Nat) (l : t≤Loop.span q+50) :
    testRun q a b t 0=run (start q a b) t 0 := by
  by_cases h : t<Loop.span q+43
  · rw [(clamp q a b).2.2.1 _ h]
  let k := t-(Loop.span q+43)
  rw [show t=Loop.span q+43+k by unfold k;omega,(clamp q a b).2.2.2 k,run_add]
  exact light_cone fun j _ z => (Nand.cut_at _ _).2 j (by unfold k at z;omega)

private theorem laterZero (u : Nat) (l : u≤225) :
    testRun q a b (Loop.span q+43+u) 0=
      run (Nand.cut (run (plate q.k a b) 43) 0) u 0 := by
  rw [(clamp q a b).2.2.2 u]
  apply light_cone
  intro i g _
  rw [copy,Nand.cut,Nand.cut,launched _ _ _ _ _ (by omega)]

private theorem lastGroup {y : Row} {u : Nat} (l : Lower y 0 45) (z : Off y 0)
    (k : 2≤u) (r : ∀j<3, run y (u-2+j) 0=false) : False := by
  apply (QueueVeto.Contact.quiet l (fun j => by simpa using z 0 j) u).2
  refine ⟨k,r 0 (by decide),?_,?_⟩
  · rw [show u-1=u-2+1 by omega];exact r _ (by decide)
  simpa only [Nat.sub_add_cancel k] using r 2 (by decide)

theorem veto (t : Nat) (l : t≤Loop.span q+268) : ¬lowAlarm q a b t := by
  rintro ⟨m,v,w⟩
  by_cases g : t≤Loop.span q+50
  · have e (s : Nat) (k : s+3≤t) (z : lowGroup q a b s) : Dip (start q a b) s := by
      refine ⟨(earlierZero q a b s (by omega)).symm.trans z.1,fun j r => ?_⟩
      rw [←earlierZero _ _ _ _ (by omega),z.2 _ r]
    have p : twice (start q a b) t := ⟨m,e _ (by omega) v,e _ (by omega) w⟩
    by_cases h : Duo.active a b
    · exact (positive q a b h).1.2 t (by omega) p
    obtain ⟨rfl,rfl⟩ := Duo.negative h
    exact (negative q t).1 p
  let u := t-(Loop.span q+43)
  have z := (ready a b q.k).veto.2
  apply lastGroup (u:=u) z.1 z.2.1 (by unfold u;omega)
  intro j h
  rw [←laterZero q a b _ (by unfold u;omega),
      show Loop.span q+43+(u-2+j)=t-3+1+j by unfold u;omega]
  exact w.2 j h

end Rule30.Coupler.Echo
