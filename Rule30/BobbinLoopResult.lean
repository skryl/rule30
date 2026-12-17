import Rule30.BobbinLoopLimit

/-!
A pair of ordinary rows for the unchanged five rules. The same
six sites mediate successive Z, Y/X, P and Y observations forever
on the growing branch. The later contact and veto experiments
are individual diagnostic copies, never calls by the controller.
-/
namespace Rule30.ForwardLoom.Bobbin.Loop
open HiddenTile.Ivy.Fifo (Word line)
open HiddenTile.Holly.Home (detector period)
open Orbit (At Last bank)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 900000

theorem ordinary :
    ∃ e : Encoding,(∀ j,e.row (input 0 false) j≠e.row (input 0 true) j ↔ j=2563) ∧
      ∀ a,let z := e.row (input 0 a)
        pair (run z 1)=test 0 a ∧
        (∀ t,line source (input 0 a) t=[] ↔ a=true ∧ 58≤t) ∧
        (∀ t,detector.fires (run z t) ↔ a=true ∧ ∃ j,t=6489+period*j) ∧
        ((∃ k,line source (input 0 a) k=[]) ↔ detector.eventually z) := by
  obtain ⟨e,h⟩ := fixed
  refine ⟨e,fun j => ?_,fun a => ?_⟩
  · rw [h,h]
    exact one j
  rw [h]
  exact ⟨(unedited a).2,branch 0 a,firing a,exactStop a⟩

theorem mediated (a b : Bool) :
    let z := control a b
    (∀ j,run (initial false) 1 j≠run (initial true) 1 j ↔ 2562≤j ∧ j≤2564) ∧
    (∀ j,control a false j≠control a true j ↔ j=2562) ∧
    control a a=run (initial a) 1 ∧
    pair z=test 0 b ∧
    (∀ t,detector.fires (run z t) ↔ b=true ∧ ∃ r,t=6488+period*r) := by
  have g := (holds 0).round
  refine ⟨fanout g,alone _ _,autonomous g a,?_,controlled (holds 0) a b⟩
  rw [control,pair,(patched g a b).1,(patched g a b).2]
  rfl

theorem sweep (k : Nat) :
    let z := run (initial false) (elapsed k)
    let e := endSite k
    Last z e ∧
    At (input 0 false) (tick 0 k) 4 (tape z e) ∧
    (tape z e).length=5*((k+1)/3+2) ∧
    recent z=Y ∧ active z=Orbit.letter (k+1) ∧
    (∀ i<k,ticket z k i=issue i) ∧
    (ticket (sample (k+1)) (k+1) k=Y ↔ k%3=1) := by
  have h := entire k (measured k)
  refine ⟨measured k,h,?_,(pieces k).1,(pieces k).2,fun _ u => recovered u,?_⟩
  · change (tape (sample k) (endSite k)).length=_
    rw [←h.2,(live 0 k).2,Orbit.count _ (Orbit.length _)]
    unfold Orbit.stride Orbit.size
    omega
  rw [recovered (by omega),marked]

theorem delayed (k : Nat) (b : Bool) :
    let z := bridge (home k) false b
    run (initial false) (elapsed (3*k))=bridge (home k) false false ∧
    Last z (endSite (3*k)) ∧ tape z (endSite (3*k))=test k b ∧
    At (input k b) (4+5*k+4) 3 (b::(P++copies Y (k+1))) ∧
    At (input k b) (4+first k) 4 (next k b) ∧
    (∀ t,line source (input k b) t=[] ↔ b=true ∧ 4+cost k≤t) ∧
    (∀ t,detector.fires (run z t) ↔ b=true ∧ ∃ r,t=6488+period*r) := by
  obtain ⟨a,c⟩ := readBridge k false b
  refine ⟨?_,a,c,before _ _ (begin k b),read _ _ (begin k b),branch k b,
    controlled (holds k) false b⟩
  rw [bridge,normal (holds k).round]
  exact again k

theorem grows (width delay : Nat) :
    ∃ k, delay<elapsed (3*k) ∧ width<(tape (sample (3*k)) (endSite (3*k))).length ∧
      marker (sample (3*k))=Y ∧ active (sample (3*k))=P ∧
      (∀ t,¬detector.fires (run (initial false) t)) ∧
      detector.fires (run (bridge (home k) false true) 6488) := by
  let k := width+delay+1
  have l := (sweep (3*k)).2.2.1
  have h := literal k false
  rw [←again] at h
  refine ⟨k,by unfold elapsed period k;omega,?_,h.1,h.2,?_,?_⟩
  · rw [sample,l]
    unfold k
    omega
  · intro t
    simp [firing]
  exact (controlled (holds k) false true _).mpr ⟨rfl,0,rfl⟩

end Rule30.ForwardLoom.Bobbin.Loop
