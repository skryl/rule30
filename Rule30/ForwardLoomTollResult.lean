import Rule30.ForwardLoomTollSimulation

/-! Common-time, common-site reception from distinct true Queue
dates. Generated and complete spurious parses. -/
namespace Rule30.ForwardLoom.Toll
open HiddenTile
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (elapsed)
open Sieve (Fits raw program beginAt Reaches)

theorem hard : ¬regular (fun w => Elm.alarm (run (code.row w))) :=
  Sieve.nonregular (fun _ _ _ h => heard h)

theorem fixed : ¬regular (fun w => Elm.detector.eventually (code.row w)) :=
  Sieve.nonregular (fun _ _ _ h => detected h)

variable {d : Nat} {u v : Bits} (h : Fits d u v) (b : Bool)

theorem works :
    let x := code.row (raw d u v b)
    let q := reader h b
    let t := Sieve.time d u v
    x=q.x ∧ simulation.Rel (beginAt d u v b) x ∧ q.Loaded program ∧
    q.tap (Sieve.address d+1)=ray d ∧
    run x t (ray d+↑t)=b ∧ run x (clock d) (spot d)=b ∧
    (Elm.alarm (run x) ↔ Reaches (beginAt d u v b)) ∧
    (Elm.alarm (run x) ↔ Elm.detector.eventually x) ∧
    (Elm.alarm (run x) ↔ ∃ j,q.RawReport (shape program) 22 j 0) ∧
    (Elm.alarm (run x) ↔ b=true ∧ u.count true=v.count true) := by
  have a := heard (b:=b) h
  refine ⟨(installed h b).trans (actual h b).symm,initialized h b,literal h b,
    location h b,?_,?_,a,a.trans (detected h).symm,?_,a.trans (Sieve.source h)⟩
  · rw [installed h b];exact contact h b
  · rw [installed h b];exact transfer h b
  exact a.trans (exists_congr fun j => (reports h b j).symm)

theorem cleared : Mirror.Report (initialEdit h true) (date d) false ∧
    Mirror.Report (laterEdit h true) (date d) false := by
  have e := edited h true
  rw [show Sieve.value u v (!true)=false by rw [Sieve.value,Sieve.Gate.value];rfl] at e
  exact e

theorem genuine (e : u.count true=v.count true) :
    let q := reader h true
    q.RawReport (shape program) 22 (Sieve.index d) 0 ∧
    (∀ j<Sieve.index d,¬q.RawReport (shape program) 22 j 0) ∧
    Sieve.stamp (raw d u v true) (Sieve.index d)=Sieve.time d u v ∧
    q.Mark 24 22 (q.row (Sieve.age d u v)) ∧
    Elm.First (run (physical h true)) (date d) ∧
    ¬q.Mark 24 22 (viewed h true) ∧
    initialEdit h true (clock d) (spot d)=false ∧
    ¬Elm.alarm (initialEdit h true) ∧ ¬Elm.alarm (laterEdit h true) := by
  have a : Sieve.Accept u v true := ⟨rfl,e⟩
  have g := Sieve.walk h a
  obtain ⟨p,r⟩ := cleared h
  refine ⟨(reports h true _).mpr ?_,fun j l v => g.2 _ l ((reports h true j).mp v),
    Sieve.onTime h a,(candidate h).2.1,(report h true).2 ((Sieve.result h).mpr a),
    erased h,toggled h true,fun f => Bool.false_ne_true (p.1.1.mp f),
    fun f => Bool.false_ne_true (r.1.1.mp f)⟩
  rw [g.1];exact Sieve.mark

theorem rejected (z : u.count true≠v.count true) :
    let q := reader h true
    let y := q.row (Sieve.age d u v)
    (∀ j w,q.parse y j w=true ↔ j=Sieve.address d ∧ w=Sieve.payload) ∧
    q.Mark 24 22 y ∧ y (q.tap (Sieve.address d+1))=true ∧
    (∀ j,elapsed program (raw d u v true) j≠Sieve.age d u v) ∧
    (∀ j,¬q.RawReport (shape program) 22 j 0) ∧
    Mirror.Report (run q.x) (date d) false ∧
    Mirror.Report (initialEdit h b) (date d) false ∧
    Mirror.Report (laterEdit h b) (date d) false := by
  have a (c : Bool) : Sieve.value u v c=false :=
    Bool.eq_false_iff.mpr fun r => z ((Sieve.result h).mp r).2
  have c := candidate h
  have f := Sieve.denied h (b:=true) (fun g => z g.2)
  refine ⟨c.1,c.2.1,c.2.2,Sieve.outside h z,fun j k => (f j).1 ((reports h true j).mp k),?_⟩
  rw [actual]
  have j := edited h b
  rw [a] at j
  exact ⟨a true ▸ report h true,j⟩

theorem enabled (e : u.count true=v.count true) :
    ¬Elm.alarm (run (physical h false)) ∧ Elm.alarm (initialEdit h false) ∧
      Elm.alarm (laterEdit h false) := by
  have a := (Sieve.result (b:=true) h).mpr ⟨rfl,e⟩
  have z := edited h false
  refine ⟨?_,z.1.1.1.mpr a,z.2.1.1.mpr a⟩
  intro g
  have b := ((Sieve.result h).mp ((report h false).1.1.mp g)).1
  contradiction

end Rule30.ForwardLoom.Toll
