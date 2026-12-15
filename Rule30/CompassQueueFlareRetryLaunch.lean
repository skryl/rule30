import Rule30.CompassQueueFlareRetryCalibrate

/-! The stalled and successful trials use a single actual moving
clock on the steering row. Both generated heads occupy site 846,
at distinct times and on distinct rays. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor
open Fast (Clock)
open Watched.Control.Motion.Vault.Ray (walk)
open Focus.Path (elapsed)
open Ruler (frame)

variable (a b : Bool)

theorem loaded : (clock a b).Loaded program := by
  have h : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (walk (fuel a b) 1).testBit (36+i.val))=Fast.raw program := by
    cases a <;> cases b <;> decide +kernel
  apply Eq.trans _ h
  unfold Clock.table
  congr 1
  funext i
  rw [←(upper a b).run 1 (36+i.val)]
  change frame (start a b) 1 (77+1+↑i.val)=_
  exact congrArg (frame (start a b) 1)
    (show (77:Int)+1+↑i.val=42+↑(36+i.val:Nat) by omega)

theorem report (i : Nat) : (clock a b).RawReport [0,1] 0 i 0 ↔
    (i=0 ∧ a=true) ∨ (i=2 ∧ b=true) :=
  ((clock a b).rawMarkedStep (p:=target) (loaded a b)
    ((clock a b).start (w:=input a b) rfl) i).symm.trans (marks a b i)

theorem firstTap : (clock a b).tap 1=74 :=
  (clock a b).locate ((upper a b).higher 32) 1 (by
    rw [show (clock a b).P=2 from rfl];cases a <;> cases b <;> decide)

theorem secondTap : (clock a b).tap 4=42+↑(second a) :=
  (clock a b).locate ((upper a b).higher (second a)) 4 (by
    rw [show (clock a b).P=2 from rfl];cases a <;> cases b <;> decide +kernel)

def offset (a : Bool) := if a then 18 else 14

theorem childTap : (clock a true).tap 7=42+↑(offset a) :=
  (clock a true).locate ((upper a true).higher (offset a)) 7 (by
    rw [show (clock a true).P=2 from rfl];cases a <;> decide +kernel)

theorem literal :
    start a b ((clock a b).tap 1)=a ∧ start a b ((clock a b).tap 4)=b := by
  rw [firstTap,secondTap]
  cases a <;> cases b <;> decide

theorem moves :
    let q := clock a b
    (∀ j,q.RawMove [0,1] (q.row 0) j ↔ j=middle a) ∧
    (∀ j,q.RawMove [0,1] (q.row (middle a)) j ↔ j=if b then 392 else 24) ∧
    (q.Mark 2 0 (q.row 0) ↔ a=true) ∧ ¬q.Mark 2 0 (q.row (middle a)) ∧
    (q.Mark 2 0 (q.row (last a b)) ↔ b=true) := by
  let q := clock a b
  have e : q.E+0=launch 0 [a,b] := rfl
  have g : q.E+middle a=launch 3 [b] := secondAge 0 a b
  have l : q.E+last a b=launch 6 (child b) := finalAge 0 a b
  refine ⟨?_,?_,?_,?_,?_⟩
  · cases a <;> cases b <;> exact q.rawMove (loaded _ _) e
  · cases b <;> exact q.rawMove (loaded _ _) g
  · have h := report a b 0
    change q.Mark 2 0 (q.row 0) ↔ _ at h
    simpa using h
  · rintro ⟨j,_,v,u⟩
    have p := ((q.parsed g ..).mp u).1
    subst j
    contradiction
  constructor
  · rintro ⟨j,u,_,h⟩
    have z := ((q.parsed l ..).mp h).2
    cases b
    · contradiction
    rfl
  rintro rfl
  exact ⟨6,[],rfl,(q.parsed l ..).mpr ⟨rfl,rfl⟩⟩

theorem qualify (t : Nat) :
    Fires (run (start a b) t) ↔
    let q := clock a b
    ∃ i,q.RawReport [0,1] 0 i 0 ∧ (∀ j<i,¬q.RawReport [0,1] 0 j 0) ∧
      t=q.P*elapsed program (input a b) i := by
  rw [agrees,Edge.matchFirst]
  simp only [Retry.report,report]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor
