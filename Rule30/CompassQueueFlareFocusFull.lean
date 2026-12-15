import Rule30.CompassQueueFlareFocusNear

/-! Test the first generated symbol after the entire original tape
has been consumed. All prior moves and the marked promotion occur on
one moving clock. Here duration depends on the full processed tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus.Full
open Nor (program target tape written)
open Near (seed period)
open CTS (next)
open Prefix (alarm)

def code := Focus.code seed program 42 List.length
def time (m : Nat) (b : Bool) := tick seed program (tape m b) 0
def place (m : Nat) (b : Bool) := pin seed program (tape m b) 0
def observer (m : Nat) (b : Bool) := reader program (tape m b) [] period

theorem installed (m : Nat) (b : Bool) :
    code.row (tape m b)=test seed program (tape m b) [] := by
  rw [code,encoded seed program 42 Near.origin,List.take_length,List.drop_length]

theorem prepared (m : Nat) (b : Bool) : (observer m b).Loaded program :=
  configured program (tape m b) [] period Near.loaded

theorem qualified (m : Nat) (b : Bool) :
    Queue.phase program (address (tape m b))=target.mark := by
  apply Fin.ext
  change address (tape m b)/3%4=1
  rw [address,Nor.length,Nor.depth]
  omega

theorem ending (m : Nat) (b : Bool) :
    Nor.atStep (tape m b) (tape m b).length=
      ⟨target.mark,Nor.added b++written (m+1)⟩ := by
  rw [Nor.length,Nor.atStep,Nor.oneMore,show iterateSource next _ _=_ from (Nor.arrival m b).1]
  change (⟨target.mark,(Nor.added b++written (m+1))++[]⟩ : CTS.Config program)=_
  rw [List.append_nil]

theorem marked (m : Nat) (b : Bool) :
    target.marked (Nor.atStep (tape m b) (tape m b).length) ↔ b=true := by
  rw [ending]
  cases b
  · exact ⟨fun v => (by cases v.2),fun v => by contradiction⟩
  exact ⟨fun _ => rfl,fun _ => ⟨rfl,rfl⟩⟩

theorem detects (m : Nat) (b : Bool) :
    rings (code.row (tape m b)) ↔ b=true := by
  rw [installed]
  apply (source seed (tape m b) [] (d:=target) (qualified m b)).trans
  rw [List.append_nil]
  exact marked m b

theorem earliest (m : Nat) :
    first (code.row (tape m true)) (315+209*time m true) := by
  have g := (detects m true).mpr rfl
  rw [installed,verdict] at g
  rw [installed]
  exact arrive _ _ _ _ g

theorem correct (m : Nat) (b : Bool) :
    Halts next target.marked (Nor.start (tape m b)) ↔ alarm.eventually (code.row (tape m b)) := by
  rw [Prefix.hears,detects]
  constructor
  · rintro ⟨i,h⟩
    cases b
    · exact False.elim ((Nor.endless m i).2 h)
    rfl
  exact fun e => ⟨_,(marked m b).mpr e⟩

theorem exposed (m : Nat) (b : Bool) :
    let c := observer m b
    let n := duration program (tape m b) 0
    let s := Nor.atStep (tape m b) (tape m b).length
    let j := address (tape m b)
    let x := code.row (tape m b)
    c.State s n ∧ c.parse (c.row n) j s.tape=true ∧
    c.tap (j+1)+↑(time m b)=place m b ∧
    (rings x ↔ c.Mark 4 1 (c.row n)) ∧
    (rings (Copy.flip (run x (time m b)) (place m b)) ↔ ¬rings x) := by
  have h := atHead (tape m b) [] period (d:=target) (qualified m b)
  dsimp only at h ⊢
  rw [List.append_nil] at h
  rw [installed]
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,?_⟩
  have g : Key.begins (test seed program (tape m b) []) :=
    Key.starting (base _ _ _)
  exact Key.diagnostic g (opens seed program _ [])

theorem priorWrite (m : Nat) (b : Bool) (i : Nat) (l : i≤m) :
    let c := observer m b
    let u := 4*i+6
    let s := Nor.atStep (tape m b) u
    let x := code.row (tape m b)
    Nor.Writes s ∧ ∃ n<duration program (tape m b) 0,
      c.State s n ∧ c.parse (c.row n) (3*u) s.tape=true ∧
      (¬alarm.fires (run x (2*n)) ∧ ¬Key.event (run x (2*n))) ∧
      ∃ t,0<t ∧ n+t≤duration program (tape m b) 0 ∧
        (∀ d,c.RawMove [0,0,4,1] (c.row n) d ↔ d=t) ∧ c.State (next s) (n+t) := by
  have g := follows program (tape m b) [] period Near.loaded (4*i+6)
    (by rw [Nor.length,Nor.depth];omega)
  dsimp only at g ⊢
  rw [List.append_nil] at g
  rw [installed]
  exact ⟨Nor.writes m b i l,g⟩

theorem repeating (m u : Nat) :
    let c := observer m false
    let s := Nor.atStep (tape m false) u
    ∃ n≥u,c.State s n ∧ ¬c.Mark 4 1 (c.row n) ∧
      ∃ t,0<t ∧ c.RawMove [0,0,4,1] (c.row n) t ∧ c.State (next s) (n+t) := by
  let c := observer m false
  have g : ∃ n≥u,c.State (Nor.atStep (tape m false) u) n := by
    induction u with
    | zero =>
      have e : c.E=launch 0 (tape m false) := by
        change launch 0 (tape m false++[])=_
        rw [List.append_nil]
      exact ⟨0,by omega,c.start e⟩
    | succ u ih =>
      obtain ⟨n,l,a⟩ := ih
      obtain ⟨p,r⟩ := c.rawTransition (prepared ..) a
      obtain ⟨t,v⟩ := p.mpr (Nor.endless m u).1
      have s := r t v
      rw [Nor.atStep,Nor.oneMore]
      exact ⟨n+t,by omega,s.2⟩
  obtain ⟨n,l,a⟩ := g
  obtain ⟨p,r⟩ := c.rawTransition (prepared ..) a
  obtain ⟨t,v⟩ := p.mpr (Nor.endless m u).1
  exact ⟨n,l,a,fun f => (Nor.endless m u).2 ((c.mark (p:=target) a).mpr f),
    t,(r t v).1,v,(r t v).2⟩

theorem continuedWrites (m i : Nat) :
    Nor.Writes (Nor.atStep (tape m false) (Nor.depth m+(4*i+2))) := by
  rw [Nor.atStep,Nor.plus,show iterateSource next _ _=_ from (Nor.arrival m false).1]
  exact Nor.forever m i

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus.Full
