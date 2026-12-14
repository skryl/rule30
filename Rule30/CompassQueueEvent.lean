import Rule30.CompassQueueRegister

/-!
A command gets only two fixed shape parameters and the moving row.
Its terminal flag distinguishes a report of emptiness from a fresh
launch. In particular the cycle entry is read from the starting ray,
not from a separately incremented control register.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue
open Pulse (Word)
open CTS (Program)

def Event (size d : Nat) (x : Row) (done : Bool) (t : Nat) : Prop :=
  let q := board d x
  if done then ∃ j, q.Pop x j none t else
    ∃ j b a e, q.Pop x j (some b) a ∧
      q.Extend (q.after x a) (if b then read size d x j else 0) e ∧ t=a+e

def production (p : Program) (j : Nat) (b : Bool) : Word :=
  if b then p.rules (phase p j) else []

def cost (p : Program) (j : Nat) (b : Bool) (w : Word) :=
  skip j b+2^(limit (j+3) w)*body (production p j b)

theorem signal (p : Program) (j : Nat) (b : Bool) (w : Word) :
    (if b then read p.size (data p).length (install p j (b::w)) j else 0)=
      signals (production p j b) := by
  rw [(hardware ..).2]
  cases b <;> simp [production,signals,body]

theorem last (p : Program) (j : Nat) (h : Bool) (t : Nat) :
    Event p.size (data p).length (install p j []) h t ↔ h=true ∧ t=skip j false := by
  let q := panel p
  rw [Event]
  rw [(hardware ..).1]
  cases h
  · simp only [if_neg (by decide : ¬false=true)]
    constructor
    · rintro ⟨_,_,_,_,a,_,_⟩
      have := (q.uniquePop a (q.endMark j)).2.1
      contradiction
    rintro ⟨h,_⟩;contradiction
  rw [if_pos rfl]
  constructor
  · rintro ⟨_,a⟩
    exact ⟨rfl,(q.uniquePop a (q.endMark j)).2.2⟩
  rintro ⟨_,rfl⟩
  exact ⟨j,q.endMark j⟩

theorem step (p : Program) (j : Nat) (b : Bool) (w : Word) (h : Bool) (t : Nat) :
    Event p.size (data p).length (install p j (b::w)) h t ↔
      h=false ∧ t=cost p j b w := by
  let q := panel p
  rw [Event]
  rw [(hardware ..).1]
  cases h
  · rw [if_neg (by decide)]
    constructor
    · rintro ⟨i,c,a,e,u,v,rfl⟩
      obtain ⟨rfl,g,rfl⟩ := q.uniquePop u (q.symbol j b w)
      have k := Option.some.inj g
      subst c
      rw [signal,install,q.advance,q.exactExtension] at v
      rw [v]
      exact ⟨rfl,rfl⟩
    rintro ⟨_,rfl⟩
    refine ⟨j,b,skip j b,2^(limit (j+3) w)*body (production p j b),q.symbol ..,?_,rfl⟩
    rw [signal,install,q.advance,q.exactExtension]
  rw [if_pos rfl]
  constructor
  · rintro ⟨_,a⟩
    have := (q.uniquePop a (q.symbol j b w)).2.1
    contradiction
  rintro ⟨h,_⟩;contradiction

theorem result (p : Program) (j : Nat) (b : Bool) (w : Word) :
    (panel p).after (install p j (b::w)) (cost p j b w)=
      install p (j+3) (w++production p j b) := by
  rw [cost,install,install,Panel.plus,Panel.advance,Panel.appended]

theorem crossed (p : Program) (j : Nat) (b : Bool) (w : Word) :
    0<cost p j b w ∧
    launch j (b::w)+cost p j b w=launch (j+3) (w++production p j b) := by
  rw [cost,←Nat.add_assoc,pop,added,Nat.add_comm (launch (j+3) w)]
  exact ⟨Nat.add_pos_left (positive ..) _,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue
