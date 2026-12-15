import Rule30.DoubleRelayDigitResult

/-!
The physical empty-test bit can be changed after it has arrived,
with no change to the unread controller or later normalized quotient.
The entire subsequent simulation and its all-time detector transfer.
-/
namespace Rule30.Two.RelayDigit
open Feedback
open Feedback.Five (Device detector)
open Recurrent

variable {p : Table} {j : Job} {w d : Nat} {x z : Row} {b c : Bool}

theorem actionFlip (p : Table) (b c : Bool) :
    (choose p b).action (index (true,!(c ^^ b)))=index (advance p b (true,!c)) := by
  rw [choose,Device.apply_seq,idle,Device.apply_map,Device.apply_map,id_eq,dispatch,identify]
  cases b <;> cases c <;> rfl

theorem slotCount (p : Table) (u : j.turn=some b) : (command p j).cost=30 := by
  have h := cost p j
  rw [Job.duration,u] at h
  change 13*(command p j).cost=390 at h
  omega

private theorem place_flip (z : Row) (m : Nat) (a : Int) :
    toggle (Wall.place z m) (6*m+a)=Wall.place (toggle z a) m := by
  funext i
  simp only [toggle,Wall.place]
  split <;> split <;> first | rfl | omega

private theorem place_move (z : Row) (m k : Nat) (l : k≤m) :
    run (Wall.place z m) (13*k)=Wall.place (frame z k) (m-k) := by
  funext i
  unfold frame Wall.place
  rw [translate]
  congr 1;omega

theorem Ready.redirect (a : Ready p j (true,c) d x) (l : j.done=false) (u : j.turn=some b) :
    let r := run (board j d x) 130
    let i := center j d-60+7
    let z := toggle r i
    r i=(c ^^ b) ∧ z i=(!(c ^^ b)) ∧
    Active p j.next (advance p b (true,!c)) d (run z 260) ∧
    ∀ t<260, ¬detector.fires (run z t) := by
  have v : (choose p b).Live (frame x 10) (remaining p j d) (index (true,c ^^ b)) := a.choice l u
  have g : (choose p b).Live (toggle (frame x 10) 7) (remaining p j d) (index (true,!(c ^^ b))) :=
    invert v
  have h := (choose p b).run g
  change Five.Held (frame _ (choose p b).cost) _ _ at h
  rw [actionFlip,choose,Device.cost_seq,RelayDigit.idle,Device.cost_map,Device.cost_map] at h
  have count := movement p l d
  rw [slotCount p u] at count
  have first : run (board j d x) 130 (center j d-60+7)=(c ^^ b) := by
    have e := congrArg (fun q : Label => q.2) (a.decision l u).1
    simpa only [probe,twist,exit] using e
  dsimp only
  refine ⟨first,by rw [toggle,if_pos rfl,first],?_,?_⟩
  · refine ⟨_,⟨h,(a.next l).clear⟩,?_⟩
    have eq : toggle (run (board j d x) 130) (center j d-60+7)=
        Wall.place (toggle (frame x 10) 7) (extent j d-10) := by
      rw [board,show 130=13*10 from rfl,place_move _ _ _ (by omega),
        show center j d-60+7=6*↑(extent j d-10:Nat)+7 by unfold center;omega,place_flip]
    rw [eq,show 260=13*20 from rfl,place_move _ _ _ (by omega),
      show extent j d-10-20=extent j.next d by omega]
    rfl
  intro t ht
  have eq : toggle (run (board j d x) 130) (center j d-60+7)=
      Wall.place (toggle (run x 130) (-53)) ((train p j).turns+d) := by
    have f : run (board j d x) 130=Wall.place (run x 130) (extent j d) := by
      funext i
      unfold board Wall.place
      rw [translate]
    rw [f,show center j d-60+7=6*↑(extent j d)+(-53) by unfold center;omega,
      place_flip,span]
  rw [eq]
  apply a.clear.1.edited a.live.base (m:=130)
  · unfold Device.turns;omega
  intro i hi;rw [toggle,if_neg (by omega)]

def decisionTime (w : Nat) := pairTime w+130
def decisionSite (w d : Nat) := center (tail w) d-60+7

theorem Active.redirect (a : Active p (work w) (true,c) d z) (l : 0<w) :
    let r := run z (decisionTime w)
    let i := decisionSite w d
    let y := toggle r i
    r i=(c ^^ low w) ∧ y i=(!(c ^^ low w)) ∧
    Active p (work (w/2)) (advance p (low w) (true,!c)) d (run y 260) ∧
    ∀ t<260, ¬detector.fires (run y t) := by
  obtain ⟨x,g,v⟩ := a.transferred l
  have e := g.redirect (lastTurn w).2.2.1 (lastTurn w).1
  rw [(lastTurn w).2.1] at e
  rw [decisionTime,run_add,v]
  exact e

theorem redirected (a : Active p (work w) (true,c) d z) (l : 0<w) (t : Nat) :
    let y := toggle (run z (decisionTime w)) (decisionSite w d)
    detector.fires (run y t) ↔
      decisionTime w+t=13*extent (work w) d+4 ∧
      p.accept (evaluate p w (true,!c))=true := by
  obtain ⟨_,_,v,s⟩ := a.redirect l
  have e := update p w (true,!c) l
  have f : 13*extent (work w) d+4=
      decisionTime w+260+(13*extent (work (w/2)) d+4) := by
    unfold extent decisionTime pairTime;omega
  dsimp only
  rw [f,e.1]
  by_cases h : t<260
  · exact iff_of_false (s _ h) (by omega)
  rw [show t=260+(t-260) by omega,run_add _ 260,v.pulse]
  exact and_congr (by omega) Iff.rfl

end Rule30.Two.RelayDigit
