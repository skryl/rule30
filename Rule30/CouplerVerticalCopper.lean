import Rule30.CouplerVertical
import Rule30.CopperEqualResult

/-! The same stationary column and the same temporal word detect
both Copper families. Neither needs a spatial-word receiver. -/
namespace Rule30.Coupler.Vertical
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Copper QueueVeto.Contact

variable (q : Loop.Setup) (b : Bool)

theorem translated {x : Row} {T s : Nat} (a : T+s=Loop.date q)
    (h : ∀ i>(31:Int)-↑T, x i=run (Loop.start q true) s i) : Prior x T := by
  have z (t : Nat) (k : t+61<T) :
      run x t (-30)=run (Loop.start q true) (s+t) (-30) := by
    rw [run_add]
    exact light_cone fun i l _ => h i (by omega)
  refine ⟨↑(Loop.entry q)-↑s,↑(Loop.shift q.k),by omega,by have := Loop.limit q.k;omega,
    ?_,?_⟩
  · intro t f
    have u := Loop.summit q
    have w := Loop.sum q
    unfold Loop.lag QueueVeto.Generated.delay at w
    rw [z _ (by omega)]
    exact Loop.earlyBlank q true _ _ (by omega)
  intro t f k
  let p := s+t-Loop.entry q
  have l : run (Loop.start q true) (s+t) (-30)=run (Loop.medium q) p (-30) := by
    rw [show s+t=Loop.entry q+p by unfold p;omega,run_add]
    exact light_cone fun i m _ => Loop.exposed q true i (by
      rw [Loop.position,Loop.ray];unfold p at m;omega)
  rw [z _ k,l,Loop.medium,Loop.evolve,show (-30:Int)+↑(Loop.shift q.k)=↑(Loop.shift q.k)-30 by
        omega,show (↑t-(↑(Loop.entry q)-↑s):Int).toNat=p by unfold p;omega]

theorem loopPrior : Prior (Loop.start q b) (Loop.date q) := by
  refine translated q (s:=0) rfl ?_
  intro i e
  rw [run,Loop.intact _ _ _ e,Loop.idle]

theorem equalPrior : Prior (Equal.start q b) (Loop.span q) := by
  refine translated q (s:=1) rfl ?_
  intro i e
  exact Equal.ahead q b i (by rw [Equal.position];exact e)

theorem loopOn : Onset (fires (Loop.start q false)) (Loop.date q+206) := by
  obtain ⟨h,p⟩ := Loop.send q.k
  exact first (loopPrior q false) h p fun i k => Loop.launched q false _ _ (by omega)

theorem equalOn : Onset (fires (Equal.start q false)) (Loop.span q+206) := by
  obtain ⟨h,p⟩ := Loop.send q.k
  exact first (equalPrior q false) h p fun i k => Equal.launched q _ _ (by omega)

theorem loopOff (t : Nat) : ¬fires (Loop.start q true) t := by
  apply never (loopPrior q true) _ _ t
  · rw [Loop.idle,Loop.restored];exact Loop.floor q.k true
  rw [Loop.idle,Loop.restored]
  exact Loop.quiet q.k

theorem equalOff (t : Nat) : ¬fires (Equal.start q true) t := by
  apply never (equalPrior q true) _ _ t
  · rw [Equal.idle,Equal.restored]
    intro i
    rw [Equal.target,Loop.edited,if_neg (by omega),Loop.floor]
  rw [Equal.idle,Equal.restored]
  exact Loop.suppress q.k

theorem loopResponse : (∃ t, fires (Loop.start q b) t) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨_,(loopOn q).1⟩ rfl
  exact iff_of_false (fun ⟨t,g⟩ => loopOff q t g) (by decide)

theorem equalResponse : (∃ t, fires (Equal.start q b) t) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨_,(equalOn q).1⟩ rfl
  exact iff_of_false (fun ⟨t,g⟩ => equalOff q t g) (by decide)

theorem loopResult (n : Nat) :
    let w := Loop.input n b
    let x := Loop.encoding.row w
    ((∃ t, fires x t) ↔ Halts CTS.next Loop.guarded (Loop.first w)) ∧
    ((∃ t, fires x t) ↔ Halts CTS.next CTS.halted (Loop.first w)) := by
  obtain ⟨a,r,u⟩ := Loop.exactSignal n b
  dsimp only
  rw [Loop.installed,loopResponse]
  exact ⟨u.symm.trans a,u.symm.trans r⟩

theorem equalResult (n : Nat) :
    let w := Equal.input n b
    let x := Equal.encoding.row w
    ((∃ t, fires x t) ↔ Halts CTS.next Equal.guarded (Copper.Pad.first w)) ∧
    ((∃ t, fires x t) ↔ Halts CTS.next CTS.halted (Copper.Pad.first w)) := by
  obtain ⟨a,r,u⟩ := Equal.exactSignal n b
  dsimp only
  rw [Equal.installed,equalResponse]
  exact ⟨u.symm.trans a,u.symm.trans r⟩

end Rule30.Coupler.Vertical
