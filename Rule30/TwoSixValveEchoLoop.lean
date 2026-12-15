import Rule30.TwoSixValveEchoResume

/-!
At any iteration of the stored increment/decrement loop, an edit
changes a physical sample at one stationary site and the very same
delay on both continuations. This sample drives the next branch.
Every further branch can use the same local forwarding rule.
-/
namespace Rule30.Two.Six.Valve.Echo
open Relay (Port station)
open Relay.Loop (contact source entry restart initial live table future state destination)

def fork (k : Nat) (e : Bool) := Echo.start (source k) e

theorem valid (k : Nat) (e : Bool) :
    Valid (fork k e) table (Relay.next table (entry k) e) := begin_at (Relay.Loop.initial k) e

theorem flags_eq (k : Nat) (e : Bool) : (fork k e).saved=Flags.mk e (!e) := by
  have t := Relay.Loop.record k e
  simp only [Finite.view,Six.encode,State.mk.injEq] at t
  have b (x : Bool) := (valid k e).saved x
  have a := b true
  have c := b false
  rw [t.2] at a c
  have g : ∀ j : Bool,
      zero (digit (Prime.pack (state j).x (state j).y) 0) true=j ∧
      zero (digit (Prime.pack (state j).x (state j).y) 0) false=(!j) := by decide
  rw [(g e).1] at a
  rw [(g e).2] at c
  exact (show ∀ a b : Flags, a.x=b.x → a.y=b.y → a=b by
    rintro ⟨x,y⟩ ⟨u,v⟩;simp;exact And.intro) _ _ (show (fork k e).saved.x=e from a)
    (show (fork k e).saved.y=(!e) from c)

theorem observed (k : Nat) (e : Bool) : read (contact k) e=e := by
  have h := congrArg Flags.x (flags_eq k e)
  simpa only [fork,start,issue,flags,contact] using h

theorem stationary (k : Nat) (e : Bool) :
    run (restart k e) (time (contact k)) (Relay.Loop.place k)=(polarity (contact k) ^^ e) := by
  have a := observed k e
  rw [read] at a
  have b : sample (contact k) e=(polarity (contact k) ^^ e) :=
    (show ∀ x y z : Bool, (x ^^ y)=z → y=(x ^^ z) by decide) _ _ _ a
  exact (Relay.translate ((contact k).input e).row (↑(Relay.Loop.tick k)) (time (contact k))
    (place (contact k))).trans b

theorem opposite (k : Nat) :
    ∃ d : Nat, 1≤d ∧ d≤2 ∧
      run (restart k true) d (Relay.Loop.place k)≠run (restart k false) d (Relay.Loop.place k) ∧
      ∀ e, ∃ j, d≤j ∧ future k e=((contact k).input e).after j := by
  obtain ⟨a,b⟩ := bounds (contact k).row.row (place (contact k))
  refine ⟨time (contact k),a,b,?_,early (Relay.Loop.initial k)⟩
  rw [stationary,stationary]
  cases polarity (contact k) <;> decide

theorem chosen (k : Nat) (e : Bool) : label (fork k e) 2=destination e := by
  rw [(valid k e).label,Finite.step]
  have t := Relay.Loop.record k e
  simp only [Finite.view,Six.encode,State.mk.injEq] at t
  have r : (state e).pc=1 := by cases e <;> rfl
  simp only [t.1,t.2,r]
  cases e <;> rfl

theorem branch (k : Nat) (e : Bool) :
    let v := fork k e
    let o := Ray.ROM.length 2
    let j := Log.limit v.board o
    let f := Log.cell (v.board.after (date v)) o
    0<date v ∧ f j=6 ∧ Pilot.Cone.label 2 f j=destination e := by
  have a := (valid k e).emission
  dsimp only at a
  rw [chosen] at a
  exact a

theorem physical (k : Nat) (e : Bool) (n : Nat) :
    (iterateSource advance (fork k e) n).board=Relay.Loop.row k e n :=
  by
    rw [(valid k e).orbit]
    simp only [fork,start,issue,Relay.Loop.row,future,Relay.step]

theorem persistent (k : Nat) (e : Bool) (n : Nat) :
    Log.halt (iterateSource advance (fork k e) n).board ↔ e=true ∧ 0<n := by
  rw [physical,Relay.Loop.persistent]

end Rule30.Two.Six.Valve.Echo
