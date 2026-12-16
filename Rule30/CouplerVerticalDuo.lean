import Rule30.CouplerVerticalVeto
import Rule30.CopperDuoEncode

/-! The same one-column temporal word works for all four branches
of the two-contact NAND reader. A shifted prehistory now uses
the extra western column of the reference anchor. -/

namespace Rule30.Coupler.Vertical
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Copper QueueVeto.Contact

variable (q : Loop.Setup) (a b : Bool)

theorem duoPrior : Prior (Duo.start q a b) (Loop.span q) := by
  have z (t : Nat) (k : t+61<Loop.span q) :
      run (Duo.start q a b) t (-30)=run (Loop.start q true) t (-30-1) := by
    rw [←Duo.lifted]
    exact light_cone fun i l _ => Duo.ahead q a b i (by rw [Equal.position];omega)
  refine ⟨↑(Loop.entry q),↑(Loop.shift q.k)-1,by omega,by have := Loop.limit q.k;omega,
    ?_,?_⟩
  · intro t f
    have u := Loop.summit q
    have w := Loop.sum q
    unfold Loop.lag QueueVeto.Generated.delay Loop.date at w
    rw [z _ (by omega)]
    exact Loop.earlyBlank q true _ _ (by omega)
  intro t f k
  let p := t-Loop.entry q
  have l : run (Loop.start q true) t (-30-1)=run (Loop.medium q) p (-30-1) := by
    conv => lhs; rw [show t=Loop.entry q+p by unfold p;omega,run_add]
    exact light_cone fun i m _ => Loop.exposed q true i (by
      rw [Loop.position,Loop.ray,Loop.date];unfold p at m;omega)
  rw [z _ k,l,Loop.medium,Loop.evolve,
    show (-30:Int)-1+↑(Loop.shift q.k)=↑(Loop.shift q.k)-1-30 by omega,
    show (↑t-↑(Loop.entry q):Int).toNat=p by unfold p;omega]

theorem duoOn (g : Duo.active a b) :
    Onset (fires (Duo.start q a b)) (Loop.span q+206) := by
  obtain ⟨l,p⟩ := Duo.blast (Duo.ready q.k a b) g
  exact first (duoPrior q a b) l p fun i k => Duo.launched q a b _ _ (by omega)

theorem duoOff (t : Nat) : ¬ fires (Duo.start q true true) t := by
  apply never (duoPrior q true true) _ _ t
  · rw [Duo.idle,Duo.restored]
    exact (Duo.ready q.k true true).1
  rw [Duo.idle,Duo.restored]
  exact Duo.shut (Duo.ready q.k true true)

theorem duoResponse : (∃ t, fires (Duo.start q a b) t) ↔ Duo.active a b := by
  by_cases h : Duo.active a b
  · exact iff_of_true ⟨_,(duoOn q a b h).1⟩ h
  obtain ⟨rfl,rfl⟩ := Duo.negative h
  exact iff_of_false (fun ⟨t,g⟩ => duoOff q t g) h

theorem duoResult (n : Nat) :
    let w := Duo.input n a b
    let x := Duo.encoding.row w
    ((∃ t, fires x t) ↔ Halts CTS.next Duo.guarded (Copper.Pad.first w)) ∧
    ((∃ t, fires x t) ↔ Halts CTS.next CTS.halted (Copper.Pad.first w)) := by
  obtain ⟨u,v⟩ := Duo.outcome n a b
  dsimp only
  rw [Duo.installed,duoResponse]
  exact ⟨v.symm,u.symm⟩

end Rule30.Coupler.Vertical
