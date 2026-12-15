import Rule30.CompassSirenBlink

/-!
The first armed response at the old end occurs for the first
marked pop itself. The observer still identifies the Queue command
and the old end before using the one-cell test.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Siren

open Pulse (Word)
open Queue (Panel limit production)
open CTS (Config initial next)
open Plan (Target)
open Ruler (frame)

def Extent (q : Panel) (x : Row) (j k : Nat) :=
  ∃ u, scan q x j [] u ∧ probe q x j u=none ∧ k=limit j u

theorem extent (q : Panel) (j k : Nat) (v : Word) :
    Extent q (q.deck j v) j k ↔ k=limit j v := by
  have a (u : Word) := scans q j [] v u
  simp only [List.nil_append] at a
  constructor
  · rintro ⟨u,h,f,rfl⟩
    obtain ⟨w,rfl⟩ := (a u).mp h
    rw [read] at f
    cases w with
    | nil => rw [List.append_nil]
    | cons b w => contradiction
  intro h
  refine ⟨v,(a v).mpr ⟨[],by simp⟩,?_,h⟩
  simpa using read q j v []

def Fired (p : Target) (x : Row) :=
  let a := (target p).prog
  let q := Queue.panel a
  ∃ j b t k n u, q.Pop x j (some b) t ∧
    Extent q (q.after x t) (j+3) k ∧
    Queue.Event a.size (Queue.data a).length x false n ∧
    Response q (q.after x n) k u

def Output (p : Target) (c : Config (target p).prog) :=
  match c.tape with
  | [] => []
  | b::_ => if b then (target p).prog.rules c.phase else []

theorem trigger (p : Target) (j : Nat) (b : Bool) (w : Word) :
    let a := (target p).prog
    Fired p (Queue.install a j (b::w)) ↔ production a j b=flag := by
  let a := (target p).prog
  let q := Queue.panel a
  let x := Queue.install a j (b::w)
  have pop : q.Pop x j (some b) (Queue.skip j b) := q.symbol ..
  have y : q.after x (Queue.skip j b)=q.deck (j+3) w := q.advance ..
  have z : q.after x (Queue.cost a j b w)=
      q.deck (j+3) (w++production a j b) := Queue.result ..
  have f : (∃ u, Response q (q.after x (Queue.cost a j b w)) (limit (j+3) w) u) ↔
      production a j b=flag := by
    rw [z]
    exact decides p q _ _ (Queue.phase a j) _
  constructor
  · rintro ⟨l,c,t,k,n,u,d,e,g,h⟩
    obtain ⟨rfl,_,rfl⟩ := q.uniquePop pop d
    obtain ⟨_,rfl⟩ := (Queue.step ..).mp g
    rw [y,extent] at e
    subst k
    exact f.mp ⟨u,h⟩
  intro h
  obtain ⟨u,g⟩ := f.mpr h
  refine ⟨j,b,_,_,_,u,pop,?_,(Queue.step ..).mpr ⟨rfl,rfl⟩,g⟩
  rw [y,extent]

theorem issued (p : Target) (c : Config (target p).prog) (x : Row)
    (s : Queue.State c x) : Fired p x ↔ Output p c=flag := by
  obtain ⟨j,a,rfl⟩ := s
  cases c with
  | mk i v =>
    dsimp only at a
    subst i
    cases v with
    | nil =>
      constructor
      · rintro ⟨_,_,_,_,_,_,_,_,g,_⟩
        have := ((Queue.last ..).mp g).1
        contradiction
      intro h;contradiction
    | cons b w => exact trigger p j b w

theorem suffix (p : Target) (c : Config (target p).prog) (f : Output p c=flag) :
    Burst (next c).tape := by
  cases c with
  | mk i v =>
    cases v with
    | nil => contradiction
    | cons b w =>
      cases b with
      | false => contradiction
      | true =>
        change (target p).prog.rules i=flag at f
        change Burst (w++(target p).prog.rules i)
        rw [f];simpa using beacon w []

theorem prior (p : Target) (w : Word) (m t : Nat)
    (g : At p w m t) (f : Fired p (frame (input p w) t)) :
    ∃ i, 4*i≤m ∧ p.marked (after (initial p.prog w) i) := by
  have d := (issued p _ _ (sound (ready p w) g).2).mp f
  have b : Burst (after (start p w) (m+1)).tape := by
    rw [add]
    exact suffix p _ d
  obtain ⟨i,k,h⟩ := (onset p w (m+1)).mp ((test ..).mpr b)
  exact ⟨i,by omega,h⟩

theorem firstGate (p : Target) (w : Word) (i : Nat) (h : First p (initial p.prog w) i) :
    (∃ t, At p w (4*i) t ∧ Fired p (frame (input p w) t)) ∧
    (∀ m<4*i, ∀ t, At p w m t → ¬Fired p (frame (input p w) t)) := by
  obtain ⟨v,_,a,b,_,_⟩ := generated p w i h
  obtain ⟨t,r⟩ := complete (ready p w) (m:=4*i) (by rw [a];exact List.cons_ne_nil _ _)
  refine ⟨⟨t,r,(issued p _ _ (sound (ready p w) r).2).mpr ?_⟩,?_⟩
  · rw [a];exact b
  intro m mt u k f
  obtain ⟨j,d,g⟩ := prior p w m u k f
  exact h.2 _ (by omega) g

theorem detectsGate (p : Target) (w : Word) :
    Halts next p.marked (initial p.prog w) ↔
    ∃ m t, At p w m t ∧ Fired p (frame (input p w) t) := by
  constructor
  · intro h
    obtain ⟨i,g⟩ := (earliest ..).mp h
    exact ⟨_,(firstGate p w i g).1⟩
  rintro ⟨m,t,a,f⟩
  obtain ⟨i,_,g⟩ := prior p w m t a f
  exact ⟨i,g⟩

end Rule30.Rotor.Front.Pair.Compass.Siren
