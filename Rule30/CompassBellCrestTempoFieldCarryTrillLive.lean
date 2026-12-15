import Rule30.CompassBellCrestTempoFieldCarryTrillGate

/-! Every stationary pair and every later moving pair on one orbit. The handoff time is detected from one raw column. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Rule30.HiddenTile
open Two.Feedback.Five
open Fir (view)
open Ruler (frame)


variable {x : Row} {r : Nat → Row} {w : Word} {k u n : Nat}

theorem live (w : Word) :
    let r := run ((Coda.code 1).row w)
    ∃u,(∀t,hears r t ↔ t=u) ∧
        (∀t,flag r u t ↔ ∃j,t=stamp j) ∧
        ∀k,
            let a := Chime.current (seq w) k
            let b := Chime.menu (seq w) k
            if k<startTurn w then
              Contacts (r (period*k+8614)) (-8614) a b ∧
              (Coda.visit w k ↔ Choral.raw ((Coda.code 1).row w) k=true)
            else
              Draw r u (stamp (k-startTurn w)) a b ∧
              (Coda.visit w k ↔ afterWait r u (stamp (k-startTurn w)) 10=true) := by
  refine ⟨restart (Coda.last w 1),heard (inputRun w),Trill.exact (ordinary w) (starts w),?_⟩
  intro k
  dsimp only
  split
  · have g : k≤Coda.last w 1 := by unfold startTurn at *;omega
    exact ⟨Coda.live w 1 k g,(Coda.marked w 1 k g).symm⟩
  have q := natural w (k-startTurn w)
  rw [Nat.add_sub_of_le (show startTurn w≤k by omega)] at q
  refine ⟨q,?_⟩
  rw [q.2.2.2]
  exact Chime.atOne _ _

theorem feedback (l : k<Coda.last w 1) (e f : Bool) :
    let r := run ((Coda.code 1).row w)
    let q := Tap.trace ((Coda.code 1).row w) k e f
    ∀u,hears r u → (∀t,hears q t ↔ t=u) ∧
      (∀t,flag q u t ↔ ∃j,t=stamp j) ∧
      ∀j,
          let t := stamp j
          Draw q u t (Recur.flip (key r u t) e f) (afterWait r u t 4) := by
  dsimp only
  intro u h
  rw [(heard (inputRun w) u).mp h]
  refine ⟨heard (trialRun l e f),Trill.exact (trial l e f) (retained l e f),?_⟩
  intro j
  rw [(natural w j).2.1,(natural w j).2.2.1]
  exact reads (trial l e f) (retained l e f) j

theorem active (h : Service r n x) (a : Oak.Last x false) (k : Nat) :
    Around (inspect r (restart n) (30*k+11)) := by
  rw [panel h a,←Nat.add_assoc,←Nat.left_distrib,atRest a _ (by decide)]
  exact nearby a _

theorem intervention (w : Word) (h : tail w=false) (k : Nat) (e f : Bool) :
    let r := run ((Coda.code 1).row w)
    ∀u,hears r u →
      let x := inspect r u (30*k+11)
      launchAt x=true ∧ x 0=true ∧ middle x e (-3)=true ∧ middle x e (-9)=true ∧
        launchAt (resume x e f 3)=true ∧ resume x e f 3 0=Recur.result (!e) (!f) ∧
        (e≠f → resume x e f 6 (-1)=false ∧ resume x e f 6 (-7)=false) := by
  dsimp only
  intro u g
  rw [(heard (inputRun w) u).mp g]
  have p := starts w
  rw [h] at p
  have b := active (ordinary w) p k
  obtain ⟨q,_,v,c,d,j,r⟩ := b.gate e f
  exact ⟨q,v,c,d,(j 3 (by decide)).2,r,fun l => (b.singles e f l).2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
