import Rule30.CompassQueueFlareRunwayLiveReject

/-! One direct installation and one stationary local detector for
two programs. The auxiliary moving reader can recover the program
shape, tape and initial age from six fixed physical cells. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Programs
open Pulse (Word)

def layout : Bool → Tape → Row
  | false => start
  | true => Live.start

def decode (x : Row) : Tape :=
  if !x 52 then .empty else if x 51 then .single (x 74)
  else .pair (x 74) (if x 74 then x 66 else x 63)

def shape (x : Row) : List Nat := [if x 42 then 2 else 1,0]

def reader (x : Row) : Fast.Clock :=
  if x 42 then Live.clock (decode x) else clock (decode x)

theorem header (b : Bool) (s : Tape) :
    layout b s 42=b ∧ decode (layout b s)=s := by
  cases b <;> cases s
  all_goals repeat' first | decide +kernel | rename_i a; cases a

theorem arranged (b : Bool) (s : Tape) :
    reader (layout b s)=if b then Live.clock s else clock s := by
  rw [reader,(header b s).1,(header b s).2]

theorem raw (b : Bool) (s : Tape) :
    let x := layout b s
    let q := reader x
    q.x=x ∧ q.E=launch 0 (tape s) ∧ q.P=2 ∧ q.d=77 ∧
    (alarm.eventually x ↔ ∃ k,q.RawReport (shape x) 1 k 0) := by
  dsimp only
  rw [arranged,shape,(header b s).1]
  cases b
  · exact ⟨rfl,rfl,rfl,rfl,alarmRaw s⟩
  exact ⟨rfl,rfl,rfl,rfl,Live.alarmRaw s⟩

theorem unique {b c : Bool} {s r : Tape} {t u : Nat}
    (h : run (layout b s) t=run (layout c r) u) : b=c ∧ s=r ∧ t=u := by
  cases b <;> cases c
  · exact ⟨rfl,Runway.unique h⟩
  · exact False.elim (Live.separated h.symm)
  · exact False.elim (Live.separated h)
  exact ⟨rfl,Live.unique h⟩

abbrev Task := Sum (CTS.Config program) (CTS.Config Live.program)

def initial (b : Bool) (w : Word) : Task :=
  if b then .inr (CTS.initial Live.program w) else .inl (CTS.initial program w)

def nextTask : Task → Task
  | .inl c => .inl (CTS.next c)
  | .inr c => .inr (CTS.next c)

def marked : Task → Prop
  | .inl c => target.marked c
  | .inr c => Live.target.marked c

def Rel : Task → Row → Prop
  | .inl c => Runway.simulation.Rel c
  | .inr c => Live.simulation.Rel c

def simulation : Simulation nextTask marked alarm where
  Rel := Rel
  finish := by
    intro c x h m
    cases c
    · exact Runway.simulation.finish h m
    exact Live.simulation.finish h m
  advance := by
    intro c x h m
    cases c
    · exact Runway.simulation.advance h m
    exact Live.simulation.advance h m

theorem single {c d : Task} {x : Row} (p : simulation.Rel c x) (q : simulation.Rel d x) :
    c=d := by
  cases c <;> cases d
  · exact congrArg Sum.inl (Runway.single p q)
  · obtain ⟨_,_,_,_,_,f⟩ := p
    obtain ⟨_,_,_,_,_,g⟩ := q
    exact False.elim (Live.separated (g.symm.trans f))
  · obtain ⟨_,_,_,_,_,f⟩ := p
    obtain ⟨_,_,_,_,_,g⟩ := q
    exact False.elim (Live.separated (f.symm.trans g))
  exact congrArg Sum.inr (Live.single p q)

def encoding (b : Bool) : Encoding := if b then Live.code else code

theorem encoded (b : Bool) (w : Word) :
    (encoding b).row w=layout b (take w) := by
  cases b
  · exact Runway.encoded w
  exact Live.encoded w

theorem initialized (b : Bool) (w : Word) (l : w.length≤2) :
    simulation.Rel (initial b w) ((encoding b).row w) := by
  cases b
  · exact Runway.initialized w l
  exact Live.initialized w l

theorem correct (b : Bool) (w : Word) (l : w.length≤2) :
    Halts nextTask marked (initial b w) ↔ alarm.eventually ((encoding b).row w) :=
  simulation.correct (initialized b w l)

theorem contrast :
    alarm.fires (run (layout false branch) 27326) ∧
      ¬alarm.eventually (layout true branch) ∧
      ∀ i, simulation.Rel (.inr (Live.current branch i))
        (run (layout true branch) (Live.stamp branch i)) :=
  ⟨(Runway.exact branch _).mpr (by decide),Live.silent.1,Live.liveVisit⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Programs
