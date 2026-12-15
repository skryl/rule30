import Rule30.HiddenTileMastClock
import Rule30.HiddenTileMastVeto

/-! The raw Queue observer is used for interpretation only. There
are no marked input symbols for the three-instruction program.
Its unique possible mark must come from the second instruction. -/
namespace Rule30.HiddenTile.Mast
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Queue
open Flare
open Flare.Retry (input fuel second middle last)
open Flare.Focus.Path (state elapsed)
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open CTS (Program initial next halted)

def program : Program where
  size := 3
  positive := by decide
  rules i := if i.val=1 then [true] else []

def target : Plan.Target where
  prog := program
  mark := ⟨2,by decide⟩
  width := 2
  expands := by decide
  fits := by
    intro i
    change (if i.val=1 then [true] else []).length≤2
    split <;> decide

variable (r a b : Bool)

theorem loaded : (launchClock r a b).Loaded program := by
  have h : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (walk (fuel a b) 1).testBit (36+i.val))=Fast.raw program := by
    cases a <;> cases b <;> decide +kernel
  apply Eq.trans _ h
  unfold Fast.Clock.table
  congr 1
  funext i
  rw [←(upper r a b).run 1 (36+i.val)]
  change frame (start r a b) 1 (80+1+↑i.val)=_
  exact congrArg (frame (start r a b) 1)
    (show (80:Int)+1+↑i.val=45+↑(36+i.val:Nat) by omega)

theorem marks (i : Nat) :
    target.marked (state program (input a b) i) ↔ i=2 ∧ b=true := by
  by_cases e : 3≤i
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [state,Flare.Focus.Path.plus]
    apply iff_of_false _ (by omega)
    have g : halted (state program (input a b) 3) := by cases a <;> cases b <;> rfl
    exact Queue.silent (p:=target) g j
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl <;>
    cases a <;> cases b <;> unfold Plan.Target.marked <;> decide

theorem report (i : Nat) :
    (launchClock false a b).RawReport [0,1,0] 2 i 0 ↔ i=2 ∧ b=true :=
  ((launchClock false a b).rawMarkedStep (p:=target) (loaded false a b)
    ((launchClock false a b).start (w:=input a b) rfl) i).symm.trans (marks a b i)

theorem raw :
    detector.eventually (start false a b) ↔
      ∃ i,(launchClock false a b).RawReport [0,1,0] 2 i 0 := by
  rw [eventually]
  constructor
  · exact fun h => ⟨2,(report a b 2).mpr ⟨rfl,h⟩⟩
  rintro ⟨i,g⟩
  exact ((report a b i).mp g).2

theorem detects :
    detector.eventually ((install false).row (input a b)) ↔
      Halts next target.marked (initial program (input a b)) := by
  rw [placed,eventually]
  constructor
  · exact fun h => ⟨2,(marks a b 2).mpr ⟨rfl,h⟩⟩
  rintro ⟨i,g⟩
  exact ((marks a b i).mp g).2

theorem steps :
    let q := launchClock false a b
    (∀ j,q.RawMove [0,1,0] (q.row 0) j ↔ j=middle a) ∧
    (∀ j,q.RawMove [0,1,0] (q.row (middle a)) j ↔ j=if b then 392 else 24) ∧
    q.parse (q.row (last a b)) 6 (Retry.child b)=true ∧
    (q.Mark 3 2 (q.row (last a b)) ↔ b=true) ∧
    (state program (input a b) 2).tape=Retry.child b := by
  let q := launchClock false a b
  have e : q.E+0=launch 0 [a,b] := rfl
  have g : q.E+middle a=launch 3 [b] := Retry.secondAge 0 a b
  have l : q.E+last a b=launch 6 (Retry.child b) := Retry.finalAge 0 a b
  have v := (q.parsed l ..).mpr ⟨rfl,rfl⟩
  refine ⟨?_,?_,v,?_,?_⟩
  · cases a <;> cases b <;> exact q.rawMove (loaded false _ _) e
  · cases b <;> exact q.rawMove (loaded false _ _) g
  · constructor
    · rintro ⟨j,u,_,h⟩
      have z := ((q.parsed l ..).mp h).2
      cases b
      · exact (List.cons_ne_nil _ _ z).elim
      rfl
    rintro rfl
    exact ⟨6,[],rfl,v⟩
  cases a <;> cases b <;> rfl

theorem generatedBefore (i : Nat)
    (m : (launchClock false a b).RawReport [0,1,0] 2 i 0) :
    (launchClock false a b).P*elapsed program (input a b) i=reading a ∧
      reading a<lock false a b := by
  obtain ⟨rfl,rfl⟩ := (report a b i).mp m
  exact ⟨by cases a <;> rfl,later a⟩

theorem retryReport (i : Nat) :
    (launchClock true a b).RawReport [0,1] 0 i 0 ↔
      (i=0 ∧ a=true) ∨ (i=2 ∧ b=true) :=
  ((launchClock true a b).rawMarkedStep (p:=Retry.target) (loaded true a b)
    ((launchClock true a b).start (w:=input a b) rfl) i).symm.trans (Retry.marks a b i)

theorem retryRaw :
    detector.eventually (start true a b) ↔
      ∃ i,(launchClock true a b).RawReport [0,1] 0 i 0 := by
  rw [eventually]
  change (a || b)=true ↔ _
  constructor
  · intro h
    rcases Bool.or_eq_true_iff.mp h with g|g
    · exact ⟨0,(retryReport a b 0).mpr (.inl ⟨rfl,g⟩)⟩
    exact ⟨2,(retryReport a b 2).mpr (.inr ⟨rfl,g⟩)⟩
  rintro ⟨i,h⟩
  rcases (retryReport a b i).mp h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp

theorem retryDetects :
    detector.eventually ((install true).row (input a b)) ↔
      Halts next Retry.target.marked (initial Retry.program (input a b)) := by
  rw [placed,retryRaw]
  exact exists_congr (fun i => (retryReport a b i).trans (Retry.marks a b i).symm)

end Rule30.HiddenTile.Mast
