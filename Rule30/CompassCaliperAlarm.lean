import Rule30.CompassCaliperStart

/-!
Remember one bit from the last main read. Report on the next
positive read, before any new appendant lookup. No write scale
or marked instruction enters this criterion.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Caliper
open ForwardTandem (load)
open ForwardSlice (Device device)
open CTS (initial next)
open Plan (Target)
open Pulse (Word)
open Siren (target input after)

def Double (d : Nat) (q : Device) (x : State) :=
  ∃ y v, Step d q x true y ∧ Record d y.view v 1

def Report (size d : Nat) (u : Row) (l : Int) (m : Nat) :=
  ∃ x, Prefix size d u l m x ∧ Double d (load size d u) x

def Alarm (size d : Nat) (u : Row) (l : Int) := ∃ m, Report size d u l m

def Hit (p : Target) (w : Word) (l : Int) :=
  Report (target p).prog.size (dim p) (input p w) l

variable {p : Target} {w : Word} {l : Int} {m : Nat} {x : State}
variable {c : CTS.Config (target p).prog}

theorem Tracks.positive (h : Tracks p x c) :
    (∃ v, Record (dim p) x.view v 1) ↔ c.tape.head?=some true := by
  obtain ⟨v,k⟩ := h.read
  constructor
  · rintro ⟨u,g⟩
    exact (k.unique (.one g)).1
  intro e
  rw [e] at k
  cases k with
  | one f => exact ⟨_,f⟩

theorem Tracks.double (h : Tracks p x c) :
    Double (dim p) (device (target p).prog) x ↔ ∃ v, c.tape=true::true::v := by
  rw [←Swing.adjacent (p:=p) h.2.1]
  constructor
  · rintro ⟨_,_,g,r⟩
    obtain ⟨q,a⟩ := h.advance g
    exact ⟨a,q.positive.mp ⟨_,r⟩⟩
  rintro ⟨a,b⟩
  obtain ⟨y,g,t⟩ := h.command a
  obtain ⟨v,r⟩ := t.positive.mpr b
  exact ⟨y,v,g,r⟩

theorem pair (a : Before p w l) (m : Nat) :
    Hit p w l m ↔ ∃ v, (after (Siren.start p w) m).tape=true::true::v := by
  unfold Hit Report
  rw [loaded]
  constructor
  · rintro ⟨x,h,k⟩
    exact (sound a h).double.mp k
  rintro ⟨v,e⟩
  obtain ⟨x,g⟩ := complete (m:=m) a (by rw [e];simp)
  exact ⟨x,g,(sound a g).double.mpr ⟨v,e⟩⟩

theorem equivalent (a : Before p w l) (m : Nat) :
    Hit p w l m ↔ ∃ t r, Swing.Twin p w m t r :=
  (pair a m).trans (Swing.pair p w m).symm

theorem prior (a : Before p w l) (g : Hit p w l m) :
    ∃ i, 4*i<m ∧ p.marked (after (initial p.prog w) i) := by
  obtain ⟨_,_,z⟩ := (equivalent a m).mp g
  exact z.prior

theorem recurring (a : Before p w l) (g : Halts next p.marked (initial p.prog w))
    (n : Nat) : ∃ m≥4*n+1, Hit p w l m := by
  obtain ⟨m,b,t,_,r,z⟩ := Swing.pairs p w g n
  exact ⟨m,b,(equivalent a m).mpr ⟨t,r,z⟩⟩

theorem exact (a : Before p w l) :
    Halts next p.marked (initial p.prog w) ↔
      Alarm (target p).prog.size (dim p) (input p w) l := by
  constructor
  · intro h
    obtain ⟨m,_,k⟩ := recurring a h 0
    exact ⟨m,k⟩
  rintro ⟨m,k⟩
  obtain ⟨i,_,g⟩ := prior a k
  exact ⟨i,g⟩

end Rule30.Rotor.Front.Pair.Compass.Caliper
