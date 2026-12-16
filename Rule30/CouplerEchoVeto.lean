import Rule30.CouplerEchoSwitch

/-! The earlier receiver history is kept when the computed output
wire is toggled on a diagnostic copy. The top contact is high. -/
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

variable (q : Loop.Setup) (b : Bool)

def group (s : Nat) :=
  film q b s 0=true ∧ ∀j<3, film q b (s+1+j) 0=false

def alarm (t : Nat) := 36≤t ∧ group q b (t-36) ∧ group q b (t-3)

private theorem preceding (t : Nat) (l : t≤Loop.span q+30) :
    film q b t 0=run (start q true b) t 0 := by
  by_cases h : t<Loop.span q+2
  · rw [film,if_pos h]
  let k := t-(Loop.span q+2)
  rw [show t=Loop.span q+2+k by unfold k;omega,(edit q b).2.2.2.2 k,run_add]
  exact light_cone fun j _ z => (toggled _).2 j (by unfold k at z;omega)

private theorem projected (t : Nat) (l : t≤266) :
    film q b (Loop.span q+2+t) 0=run (toggle (run (plate q.k true b) 2)) t 0 := by
  rw [(edit q b).2.2.2.2 t,physical _ _ _ l]

private theorem laterGroup (s : Nat) (l : s+3≤266) :
    group q b (Loop.span q+2+s) ↔ Dip (toggle (run (plate q.k true b) 2)) s := by
  rw [group,Dip,projected _ _ _ (by omega)]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  apply forall_congr'
  intro k
  rw [Nat.add_assoc (Loop.span q+2) s 1,Nat.add_assoc (Loop.span q+2) (s+1) j,
    projected _ _ _ (by omega)]

private theorem later (t : Nat) (h : 36≤t) (l : t≤266) :
    alarm q b (Loop.span q+2+t) ↔ twice (toggle (run (plate q.k true b) 2)) t := by
  rw [alarm,twice,show Loop.span q+2+t-36=Loop.span q+2+(t-36) by omega,
    show Loop.span q+2+t-3=Loop.span q+2+(t-3) by omega,
    laterGroup _ _ _ (by omega),laterGroup _ _ _ (by omega)]
  exact and_congr (by omega) Iff.rfl

private theorem clear (t : Nat) (l : t≤36) :
    ¬QueueVeto.Contact.three (toggle (run (plate q.k true b) 2)) 0 t := by
  cases b
  · have z := disable (ready true false q.k)
    exact (QueueVeto.Contact.quiet z.1 (fun j => by simpa using z.2 0 j) t).2
  have z := enable (ready true true q.k)
  exact (QueueVeto.Contact.silent (a:=4) (fun u r => (z.1.1 u (by omega)).1)).2

private theorem idleStart (t : Nat) (g : t≤Loop.span q+30) :
    ¬twice (start q true b) t := by
  cases b
  · exact (positive q true false (by decide)).1.2 t (by omega)
  exact (negative q t).1

private theorem fromGroup {x : Row} (u : Nat) (h : 2≤u)
    (a : ∀j<3, run x (u-2+j) 0=false) : QueueVeto.Contact.three x 0 u := by
  refine ⟨h,a 0 (by decide),?_,?_⟩
  · rw [show u-1=u-2+1 by omega];exact a _ (by decide)
  simpa only [Nat.sub_add_cancel h] using a 2 (by decide)

theorem noEarlier (t : Nat) (l : t<Loop.span q+2+36) : ¬alarm q b t := by
  rintro ⟨m,v,w⟩
  by_cases g : t≤Loop.span q+30
  · have e (s : Nat) (k : s+3≤t) (z : group q b s) : Dip (start q true b) s := by
      refine ⟨(preceding q b s (by omega)).symm.trans z.1,fun j r => ?_⟩
      rw [←preceding _ _ _ (by omega),z.2 _ r]
    have p : twice (start q true b) t := ⟨m,e _ (by omega) v,e _ (by omega) w⟩
    exact idleStart q b t g p
  let u := t-(Loop.span q+2)
  apply clear q b u (by unfold u;omega)
  have a (j : Nat) (r : j<3) :
      run (toggle (run (plate q.k true b) 2)) (u-2+j) 0=false := by
    rw [←projected q b _ (by unfold u;omega),show Loop.span q+2+(u-2+j)=t-3+1+j by
      unfold u;omega]
    exact w.2 j r
  exact fromGroup u (by unfold u;omega) a

theorem blocked (t : Nat) (l : t≤Loop.span q+268) : ¬alarm q false t := by
  by_cases h : t<Loop.span q+2+36
  · exact noEarlier q false t h
  let u := t-(Loop.span q+2)
  rw [show t=Loop.span q+2+u by unfold u;omega,later _ _ _ (by unfold u;omega)
    (by unfold u;omega)]
  have g := disable (ready true false q.k)
  have p : Approach (toggle (run (plate q.k true false) 2)) 0 := fun _ _ => Nat.zero_le _
  exact (never p (by exact g.1) g.2 u).1

theorem raised : Onset (alarm q true) (Loop.span q+108) := by
  let y := toggle (run (plate q.k true true) 2)
  have g := enable (ready true true q.k)
  have p : Approach y 0 := fun _ _ => Nat.zero_le _
  have h : Onset (twice y) 106 := (first p g.1 g.2 (by decide) (by decide)
    (fun i _ => by rw [Nat.zero_add])).1
  constructor
  · rw [show Loop.span q+108=Loop.span q+2+106 by omega,later _ _ _ (by decide) (by decide)]
    exact h.1
  intro t l
  by_cases r : t<Loop.span q+2+36
  · exact noEarlier q true t r
  let u := t-(Loop.span q+2)
  rw [show t=Loop.span q+2+u by unfold u;omega,later _ _ _ (by unfold u;omega)
    (by unfold u;omega)]
  exact h.2 u (by unfold u;omega)

end Rule30.Coupler.Echo
