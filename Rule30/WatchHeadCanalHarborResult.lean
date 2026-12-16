import Rule30.WatchHeadCanalHarborQueue

/-! All-time stationary alarm exactly for first-step exhaustion.
True and false contacts are taken at the first actual successor
launch. No detector consults the reader. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harbor
open Fast (Clock)
open Compass.Pulse (Word)
open Unison (bobbin)

variable (u : Word)

theorem begins : Unison.input u=false::(Unison.input u).tail := by
  rcases u with (_|⟨(_|_),_⟩) <;> rfl

theorem afterOne : Unison.tape u 1=(Unison.input u).tail := by
  unfold Unison.tape Unison.tapeAt
  rw [begins]
  rfl

theorem empty : Unison.tape u 1=[] ↔ u.head?=none := by
  rw [afterOne]
  rcases u with (_|⟨(_|_),_⟩) <;> simp [Unison.input,ForwardLoom.Bobbin.Fifo.load,
    ForwardLoom.Bobbin.Logic.bit,ForwardLoom.Bobbin.X,ForwardLoom.Bobbin.Y]

theorem successor : (clock u).E+3=Queue.launch 3 (Unison.tape u 1) := by
  have h := (Queue.crossed bobbin 0 false (Unison.input u).tail).2
  rw [←begins] at h
  rw [afterOne]
  simpa [Queue.production,Queue.cost,Queue.body,Queue.skip] using h

theorem instant : Unison.instant u 1=768 := by
  have h : Queue.launch 0 (Unison.input u)+3=Queue.launch 3 (Unison.tape u 1) := successor u
  change 256*(Queue.launch 3 (Unison.tape u 1)-Queue.launch 0 (Unison.input u))=768
  rw [←h,Nat.add_sub_cancel_left]

theorem command :
    let c := clock u
    let s := CTS.initial bobbin (Unison.input u)
    c.State s 0 ∧ c.parse (c.row 0) 0 (Unison.input u)=true ∧
    (∀d,c.RawMove (Fast.shape bobbin) (c.row 0) d ↔ d=3) ∧
    c.State (CTS.next s) 3 ∧ c.parse (c.row 3) 3 (Unison.tape u 1)=true := by
  dsimp only
  have a : (clock u).E+0=Queue.launch 0 (Unison.input u) := rfl
  refine ⟨(clock u).start rfl,((clock u).parsed a ..).mpr ⟨rfl,rfl⟩,?_,
    ?_,((clock u).parsed (successor u) ..).mpr ⟨rfl,rfl⟩⟩
  · rw [begins] at a
    intro d
    simpa [Queue.production,Queue.cost,Queue.body,Queue.skip] using
      (clock u).rawMove (loaded u) a d
  rw [Flare.Focus.started,begins,Flare.Focus.step]
  simp only [Queue.production,Bool.false_eq_true,if_false,List.append_nil]
  exact ⟨3,rfl,by simpa only [afterOne] using successor u⟩

theorem stops :
    (¬∃d,(clock u).RawMove (Fast.shape bobbin) ((clock u).row 3) d) ↔
      Unison.tape u 1=[] := by
  rw [((clock u).rawTransition (loaded u) (command u).2.2.2.1).1,Classical.not_not]
  rw [afterOne,begins,Flare.Focus.started,Flare.Focus.step]
  simp [CTS.halted,Queue.production,Flare.Focus.cfg]

set_option maxRecDepth 8000

theorem physical :
    let c := clock u
    let r := c.row 3
    r (c.tap 4)=false ∧ r (c.tap 5)=false ↔ Unison.tape u 1=[] := by
  dsimp only
  rw [(positions u).2.2.1,(positions u).2.2.2,empty]
  change run (board u.head?) 768 812=false ∧ run (board u.head?) 768 810=false ↔ _
  rw [(values _).1,(values _).2]
  rcases u.head? with (_|(_|_)) <;> decide

theorem exact (t : Nat) :
    (reply true).fires (run (clock u).x t) ↔ t=3380 ∧ Unison.tape u 1=[] := by
  rw [empty]
  exact plain u.head? t

theorem alarm :
    (reply true).eventually (clock u).x ↔
      ¬∃d,(clock u).RawMove (Fast.shape bobbin) ((clock u).row 3) d := by
  rw [stops]
  constructor
  · rintro ⟨t,g⟩
    exact ((exact u t).mp g).2
  exact fun h => ⟨3380,(exact u _).mpr ⟨rfl,h⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harbor
