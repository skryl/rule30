import Rule30.ForwardLoomSieveSimulation
import Rule30.ForwardLoomSieveVeto

/-! An intrinsic response to a marked command with arbitrarily
many generated passes. The horizon is prepared from the raw launch
and size. A parsed candidate alone is insufficient. -/
namespace Rule30.ForwardLoom.Sieve
open HiddenTile
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular)
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (elapsed state)

variable {d : Nat} {u v : Bits} {b : Bool}

theorem heard (h : Fits d u v) :
    Elm.alarm (run (code.row (raw d u v b))) ↔ Reaches (beginAt d u v b) := by
  rw [installed h b]
  exact answer h

theorem detected (h : Fits d u v) :
    Elm.detector.eventually (code.row (raw d u v b)) ↔ Reaches (beginAt d u v b) :=
  (simulation.correct (initialized h b)).symm

theorem hard : ¬regular (fun w => Elm.alarm (run (code.row w))) :=
  nonregular (fun _ _ _ h => heard h)

theorem fixedWord : ¬regular (fun w => Elm.detector.eventually (code.row w)) :=
  nonregular (fun _ _ _ h => detected h)

theorem works (h : Fits d u v) (b : Bool) :
    let x := code.row (raw d u v b)
    let q := clock d u v b
    x=q.x ∧ simulation.Rel (beginAt d u v b) x ∧ q.Loaded program ∧
    q.tap (address d+1)+↑(time d u v)=point d u v ∧
    run x (time d u v) (point d u v)=b ∧
    (Elm.alarm (run x) ↔ Reaches (beginAt d u v b)) ∧
    (Elm.alarm (run x) ↔ Elm.detector.eventually x) ∧
    (Elm.alarm (run x) ↔ ∃ j,q.RawReport (shape program) 22 j 0) ∧
    (Elm.alarm (run x) ↔ b=true ∧ u.count true=v.count true) := by
  have a := heard (b:=b) h
  refine ⟨(installed h b).trans (actual d u v b).symm,initialized h b,loaded _ _ _ _,
    location d u v b,?_,a,a.trans (detected h).symm,?_,a.trans (source h)⟩
  · rw [installed h b]
    exact contact h b
  exact a.trans (exists_congr fun j => (reports d u v b j).symm)

theorem generated (h : Fits d u v) (e : u.count true=v.count true) {j : Nat} (l : j≤d) :
    let w := raw d u v true
    let q := clock d u v true
    let k := size d+(work d-work j)
    state program w k=stage (3^j) (2^j) true ∧
    q.parse (q.row (elapsed program w k)) (3*k) (train (3^j) (2^j) true)=true := by
  have a : Accept u v true := ⟨rfl,e⟩
  have g := generatedAt h a l
  have f : state program (raw d u v true) (size d+(work d-work j))=stage (3^j) (2^j) true := g.1
  have r : (stage (3^j) (2^j) true).tape≠[] := by
    apply List.ne_nil_of_length_pos
    rw [stage,atPhase]
    dsimp only
    rw [train_size];omega
  have p := (resumed d u v true (j:=size d+(work d-work j)) (g.live r)).2
  rw [f] at p
  exact ⟨f,p⟩

theorem genuine (h : Fits d u v) (e : u.count true=v.count true) :
    let q := clock d u v true
    let w := raw d u v true
    q.RawReport (shape program) 22 (index d) 0 ∧
    (∀ j<index d,¬q.RawReport (shape program) 22 j 0) ∧
    stamp w (index d)=time d u v ∧
    q.Mark program.size 22 (q.row (age d u v)) ∧
    Elm.First (run (physical d u v true)) (date d u v) ∧
    ¬q.Mark program.size 22 (editedView d u v true) ∧
    ¬Elm.alarm (cut d u v true) ∧ ¬∃t,Elm.detector.fires (cut d u v true t) := by
  have a : Accept u v true := ⟨rfl,e⟩
  have g := firstMarked h a
  exact ⟨g.1,g.2.1,onTime h a,(candidate h).2.1,essential h e⟩

theorem rejected (h : Fits d u v) (z : u.count true≠v.count true) :
    let q := clock d u v true
    let y := q.row (age d u v)
    (∀ j w,q.parse y j w=true ↔ j=address d ∧ w=payload) ∧
    q.Mark program.size 22 y ∧ y (q.tap (address d+1))=true ∧
    (∀ j,elapsed program (raw d u v true) j≠age d u v) ∧
    (∀ j,¬q.RawReport (shape program) 22 j 0) ∧
    (∀ k,∃ j≥k,writes (state program (raw d u v true) j)) ∧
    Mirror.Report (run q.x) (date d u v) false ∧
    Mirror.Report (cut d u v true) (date d u v) false := by
  have a : ¬Accept u v true := fun g => z g.2
  have f := continuing h a
  have c := candidate h
  refine ⟨c.1,c.2.1,c.2.2,outside h z,f.1,f.2.1,?_⟩
  rw [actual]
  exact shielded h z true

end Rule30.ForwardLoom.Sieve
