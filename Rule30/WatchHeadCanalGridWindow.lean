import Rule30.WatchHeadCanalGridPath

/-! The clocked alarm time does not use a launch, a previous
mark, or an answer. The first positive grid contact is strictly
inside the first marked command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Grid
open Compass.Pulse (Word)
open Edge (detector)

variable {w : Word} {j u : Nat}

theorem power {m : Nat} (l : j<m) :
    2^(36*m)=128*unit m ∧ j<unit m := by
  have a : m≤36*m-7 := by omega
  constructor
  · unfold unit
    calc
      2^(36*m) = 2^(7+(36*m-7)) := by congr 1;omega
      _ = _ := by rw [Nat.pow_add]
  exact Nat.lt_trans l (Nat.lt_of_lt_of_le (show m<2^m from Nat.lt_two_pow_self)
    (Nat.pow_le_pow_right (by decide) a))

theorem opens (h : ready w j) (l : j<w.length)
    (p : Path (sender w) 0 (turn w.length j) u) :
    2*u<time w.length j := by
  obtain ⟨b,v,_,g,n⟩ := history h l
  have a := (covered p).2
  rw [g.1] at a
  have q := (Queue.range (3*turn w.length j) (b::v)).2
  rw [show limit (3*turn w.length j) (b::v)=36*w.length by
    rw [limit,List.length_cons];omega,(power l).1] at q
  change _+u=launch _ (b::v) at a
  unfold time
  omega

theorem closes (l : j<w.length) (v : Word)
    (n : turn w.length j+1+v.length=12*w.length) :
    time w.length j<2*cost prog (3*turn w.length j) true v := by
  have ph : phase prog (3*turn w.length j)=goal.mark := by
    apply Fin.ext
    change (3*turn w.length j)/3%3=2
    unfold turn;omega
  have y : production prog (3*turn w.length j) true=[true] := by
    rw [production,ph];rfl
  have z := (power l).2
  rw [cost,show limit (3*turn w.length j+3) v=36*w.length by unfold limit;omega,
    (power l).1,y,show body [true]=6 by decide]
  unfold time
  omega

theorem interval (h : First w j) (p : Path (sender w) 0 (turn w.length j) u) :
    let a := sender w
    a.Mark 3 2 (a.row u) ∧ 2*u<time w.length j ∧
    ∃ d, a.RawMove (Fast.shape prog) (a.row u) d ∧
      time w.length j<2*(u+d) ∧
      ∀ e, a.RawMove (Fast.shape prog) (a.row u) e → e=d := by
  intro a
  obtain ⟨b,v,g,e,n⟩ := history (readyAt h) h.hit.2
  have z := (covered p).2
  rw [e.1] at z
  have t : b=true := Option.some.inj (g.symm.trans h.hit.1)
  subst b
  change a.E+u=launch _ (true::v) at z
  refine ⟨((boundary (readyAt h) h.hit.2 p).1.mpr h.hit.1),opens (readyAt h) h.hit.2 p,
    _,(a.rawMove (loaded w) z _).mpr rfl,?_,fun r s => (a.rawMove (loaded w) z r).mp s⟩
  have r := closes h.hit.2 v n
  omega

theorem report (h : First w j) :
    let a := sender w
    let k := turn w.length j
    let t := time w.length j
    tally (source w) k=3*w.length ∧
    (∀ i<k, ¬goal.marked (iterateSource CTS.next (source w) i)) ∧
    (∀ m<t, ¬detector.fires (run a.x m)) ∧ detector.fires (run a.x t) ∧
    ∃ u d, Path a 0 k u ∧ a.Mark 3 2 (a.row u) ∧ a.RawMove (Fast.shape prog) (a.row u) d ∧
      2*u<t ∧ t<2*(u+d) := by
  obtain ⟨_,_,_,e,_⟩ := history (readyAt h) h.hit.2
  obtain ⟨u,p⟩ := live (readyAt h) h.hit.2
  obtain ⟨g,l,d,v,y,_⟩ := interval h p
  exact ⟨e.2.2,fun _ q => (passing e.2.1 q).2,before h,active h,u,d,p,g,v,l,y⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Grid
