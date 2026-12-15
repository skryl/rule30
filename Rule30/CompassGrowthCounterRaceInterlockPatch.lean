import Rule30.CompassGrowthCounterRaceInterlockContact

/-!
A fixed-width replacement at time zero. Truncating the backward
construction to eleven sites leaves the entire required strip.
No cell is modified during evolution.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Interlock
open Quick.Seven.Library.Steer.Back (repair restore)
open Queue.Flare (lit)
open Stop (detector)

def pullback (z : Row) (u : Nat) := repair z u (-9) (trigger (run z u))

def patch (z : Row) (u : Nat) : Row := fun j =>
  if -19-↑u≤j ∧ j≤ -9-↑u then pullback z u j else z j

theorem restored (z : Row) (u : Nat) :
    run (pullback z u) u=trigger (run z u) ∧
      ∀ t≤u,∀ j> (-9:Int)-↑u+↑t,run (pullback z u) t j=run z t j := by
  apply restore
  intro j l
  rw [trigger,flip,Growth.replace,if_neg (by omega)]

theorem outside (z : Row) (u : Nat) (j : Int) (l : j< -19-↑u ∨ -9-↑u<j) :
    patch z u j=z j := by rw [patch,if_neg (by omega)]

theorem pre (z : Row) (u t : Nat) (j : Int) (h : -9-↑u+↑t<j) :
    run (patch z u) t j=run z t j := by
  apply light_cone
  intro k l _
  exact outside _ _ _ (by omega)

theorem put (z : Row) (u : Nat) : Input (run (patch z u) u) (run z u) := by
  intro j l
  rw [←(restored z u).1]
  apply light_cone
  intro k w _
  rw [patch]
  split
  · rfl
  exact ((restored z u).2 0 (by omega) k (by omega)).symm

theorem difference (z : Row) (u : Nat) :
    Rightmost (patch z u) z (-9-↑u) := by
  refine ⟨?_,fun j h => outside _ _ _ (by omega)⟩
  intro e
  have q : run (patch z u) u (-9)=run z u (-9) := by
    apply light_cone
    intro k w _
    by_cases b : k= -9-↑u
    · rw [b,e]
    exact outside _ _ _ (by omega)
  rw [put z u _ (by decide),trigger,flip,Growth.replace,if_pos rfl] at q
  simp at q

structure Live (p s m y : Nat) (r : Option (Fin 13)) (z : Row) : Prop
    extends Pass p s m y r z where
  dark : ∀ t<s,¬detector.fires (run z t)

variable {p s m y k : Nat} {r : Option (Fin 13)} {z : Row}

theorem initial (p y : Nat) : Live p (meet p) 2 y none (board p p (plan y)) :=
  ⟨Store.start p y,fun _ h => Cascade.safe _ (Nat.le_refl p) (Nat.le_refl p) (by omega)⟩

theorem Live.next (a : Live p s m y r z) (h : 0<y) (q : hit (phase y)=false) :
    Live p (finish p (m+y)) (restart m y) (y/13) (some (phase y)) z := by
  refine ⟨a.toPass.next h q,?_⟩
  intro t l
  by_cases b : t<s
  · exact a.dark _ b
  exact a.toPass.safe (by omega) (by omega)

theorem Live.before (a : Live p s m y r z) (e : k<y) (t : Nat)
    (h : t≤visit p (m+k)+3) : ¬detector.fires (run z t) := by
  by_cases b : t<s
  · exact a.dark _ b
  exact a.toPass.safe (by omega) (by unfold finish visit;unfold visit at h;omega)

theorem alarm (a : Live p s m y r z) (e : k<y) :
    Queue.Flare.first (patch z (time p (m+k))) (visit p (m+k)+3) := by
  have b := (put z (time p (m+k))).first (clear a.toPass e)
  have q := sync p (m+k)
  rw [show visit p (m+k)+3=time p (m+k)+17 by omega]
  refine ⟨by rw [run_add];exact b.1,?_⟩
  intro t l
  by_cases h : t<time p (m+k)
  · rw [lit,pre _ _ _ _ (by omega),pre _ _ _ _ (by omega),pre _ _ _ _ (by omega),
      pre _ _ _ _ (by omega)]
    exact fun f => a.before e t (by omega) ((Stop.fires _).mpr f)
  rw [show t=time p (m+k)+(t-time p (m+k)) by omega,run_add]
  exact b.2 _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Interlock
