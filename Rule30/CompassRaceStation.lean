import Rule30.CompassRaceOrder

/-!
A stationary launch test. The two periodic exteriors use different
gates. A Queue station watches a single bit. A Ring station watches
a pair at distance 143. The observer chooses where to place them.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Race
open Pulse (Word)
open CTS (Program)
open Ruler (frame)

abbrev Sensor := Row → Int → Bool

def Fires (f : Sensor) (x : Row) (i : Int) (t : Nat) :=
  f (run x t) i=true ∧ ∀ a<t, f (run x a) i=false

def Exact (f : Sensor) (x : Row) (r : Int) :=
  ∀ t : Nat, Fires f x (r+t) t

def gate : Sensor := fun x i => x i

theorem ringGate (j : Nat) (w : Word) : Exact Beam.trigger (Ring.row j w) 6 :=
  Beam.first (Beam.present _)

theorem queueGate (p : Program) (j : Nat) (w : Word) :
    Exact gate (Queue.install p j w) (Queue.stop p) := by
  let x := Queue.install p j w
  let i := Queue.stop p
  have h : ∀ k>i, (Queue.panel p).e.seed k=false := HeadSplit.above _ _
  have y : (Queue.panel p).e.seed i=true := by
    change HeadSplit.header (Queue.data p).length (Watched.pack (Queue.data p)) i=true
    rw [HeadSplit.header,if_pos (.inr rfl)]
  have u : x i=true ∧ ∀ k>i,x k=false := by
    unfold x Queue.install Queue.Panel.deck
    rw [(Queue.panel p).fromSeed]
    exact ⟨(Pulse.dark h _).1.trans y,(Pulse.dark h _).2⟩
  intro t
  constructor
  · exact (Pulse.dark u.2 _).1.trans u.1
  intro a v
  change run x a (i+t)=false
  rw [←Int.sub_add_cancel (i+↑t) (↑a)]
  exact (Pulse.dark u.2 a).2 _ (by omega)

theorem firesUnique {f : Sensor} {x : Row} {i : Int} {t u : Nat}
    (a : Fires f x i t) (b : Fires f x i u) : t=u := by
  by_cases h : t<u
  · have := b.2 _ h;rw [a.1] at this;contradiction
  by_cases h : u<t
  · have := a.2 _ h;rw [b.1] at this;contradiction
  omega

def Flight (f : Sensor) (x : Row) (i s : Int) (d : Nat) :=
  ∃ a, Fires f x i a ∧ Hit (frame x a) s d

def Contest (f : Sensor) (x : Row) (r s : Int) (u : Nat) (cs : List Nat) (b : Nat) :=
  b∈cs ∧ ∃ d, Flight f x (r+↑(u*b:Nat)) s d ∧
    ∀ n∈cs, n≠b → ∃ z, Flight f x (r+↑(u*n:Nat)) s z ∧ z<d

theorem opens {f : Sensor} {x : Row} {r : Int} (h : Exact f x r) (s : Int) (u n d : Nat) :
    Flight f x (r+↑(u*n:Nat)) s d ↔ Leg x s u n d := by
  constructor
  · rintro ⟨a,p,g⟩
    rwa [firesUnique p (h _)] at g
  exact fun z => ⟨_,h _,z⟩

theorem starts {f : Sensor} {x : Row} {r : Int} (h : Exact f x r)
    (s : Int) (u : Nat) (cs : List Nat) (b : Nat) :
    Contest f x r s u cs b ↔ Win x s u cs b := by
  simp only [Contest,Win,opens h]

end Rule30.Rotor.Front.Pair.Compass.Race
