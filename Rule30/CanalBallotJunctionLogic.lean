import Rule30.CanalBallotJunctionFacts
import Rule30.CanalBallotRepairRead

/-! On an ordinary phase-11 half-line the next three bits suffice to
compute a Boolean result. The entire higher suffix is irrelevant. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction
open Screen (Seen Keep)
open Meter.Thirteen.Cycle (solo pair slot)
set_option Elab.async false

def Sense (x : Row) (b : Int) (a c e : Bool) :=
  Lower x b 11 ∧ x (b+1)=a ∧ x (b+2)=c ∧ x (b+3)=e

def Eight (x : Row) (s : Int) (p : Bool) := Seen x s 26 34 (line p)
def Nine (x : Row) (s : Int) (p : Bool) := Seen x s 45 26 (start p)
def Ten (x : Row) (s : Int) (p : Bool) := Seen x s 65 19 (next p)

def eight (x : Row) (s : Int) := slot (x (s+34)) (x (s+33)) ++ [x (s+31)]

variable {x : Row} {b s : Int} {a c e p : Bool} {y : Nat → Row} {t : Nat}

theorem Sense.inlet (h : Sense x b a c e) :
    Seen x (b-41) 12 44 (input a c e) := by
  have g : Seen x b 11 3 (bits a c e) := by
    refine ⟨h.1,?_⟩
    intro i l
    rcases show i=0 ∨ i=1 ∨ i=2 by omega with j|j|j
    · rw [j,show b+1+↑(0:Nat)=b+1 by omega,h.2.1]
      cases a <;> cases c <;> cases e <;> decide
    · rw [j,show b+1+↑(1:Nat)=b+2 by omega,h.2.2.1]
      cases a <;> cases c <;> cases e <;> decide
    rw [j,show b+1+↑(2:Nat)=b+3 by omega,h.2.2.2]
    cases a <;> cases c <;> cases e <;> decide
  have z := Train.slide (r:=12) (w:=0xb43a3761b3) g (by decide +kernel) (by decide)
  cases a <;> cases c <;> cases e <;> exact z

theorem Sense.logic (h : Sense (y t) b a c e) (g : Keep y t 33 (b+3)) :
    Eight (y (t+14)) (b-41) (signal a c e) ∧ Nine (y (t+33)) (b-41) (signal a c e) := by
  have r := h.inlet
  have q (n : Nat) (l : n≤33) : Keep y t n (b-41+↑(Repair.band 44 (input a c e)).width) :=
    g.cut (r:=0) (by omega) (by change b-41+44≤b+3;omega)
  exact ⟨(Screen.transmit (q 14 (by decide)) r.1 (Repair.provide r (by decide)) (early a c e)).2,
    (Screen.transmit (q 33 (by decide)) r.1 (Repair.provide r (by decide)) (gate a c e)).2⟩

theorem Nine.copy (h : Nine (y t) s p) (g : Keep y t 20 (s+26)) :
    Ten (y (t+20)) s p :=
  (Screen.transmit g h.1 (Repair.provide h (by decide)) (Junction.copy p)).2

theorem Eight.read (h : Eight x s p) :
    x (s+34)=(!p) ∧ eight x s=if p then solo else pair := by
  rw [eight,show s+34=s+1+↑(33:Nat) by omega,show s+33=s+1+↑(32:Nat) by omega,
    show s+31=s+1+↑(30:Nat) by omega,Train.low h (by decide),Train.low h (by decide),
    Train.low h (by decide)]
  cases p <;> exact ⟨rfl,rfl⟩

theorem Nine.edit (h : Nine x s p) (u : Bool) :
    Nine (Repair.firstRow x s u) s (p ^^ u) := by
  have q := Repair.setBit h u 25
  rw [show s+1+↑(25:Nat)=s+26 by omega] at q
  cases p <;> cases u <;> exact q

theorem Nine.read (h : Nine x s p) :
    x (s+26)=(!p) ∧ Repair.zero x s=if p then pair else solo := by
  rw [Repair.zero,show s+26=s+1+↑(25:Nat) by omega,show s+25=s+1+↑(24:Nat) by omega,
    show s+24=s+1+↑(23:Nat) by omega,Train.low h (by decide),Train.low h (by decide),
    Train.low h (by decide)]
  cases p <;> exact ⟨rfl,rfl⟩

theorem Ten.edit (h : Ten x s p) (v : Bool) :
    Ten (Gate.switch x (s+19) v) s (p ^^ v) := by
  have q := Repair.setBit h v 18
  rw [show s+1+↑(18:Nat)=s+19 by omega] at q
  cases p <;> cases v <;> exact q

theorem Ten.read (h : Ten x s p) : x (s+19)=p := by
  rw [show s+19=s+1+↑(18:Nat) by omega,Train.low h (by decide)]
  cases p <;> rfl

theorem Nine.drive (h : Nine x s p) (u v : Bool) :
    Ten (Repair.lastRow x s u v) s ((p ^^ u) ^^ v) := by
  have g := h.edit u
  have q := Nine.copy (y:=run (Repair.firstRow x s u)) (t:=0) g (Screen.ordinary _ _ _ _)
  exact q.edit v

theorem logic (h : Lower x b 11) (u v : Bool) :
    let f := signal (x (b+1)) (x (b+2)) (x (b+3))
    let s := b-41
    let y := run x 33
    run x 14 (b-7)=(!f) ∧ y (b-15)=(!f) ∧ run x 53 (b-22)=f ∧
    Repair.lastRow y s u v (b-22)=((f ^^ u) ^^ v) := by
  have g : Sense x b (x (b+1)) (x (b+2)) (x (b+3)) := ⟨h,rfl,rfl,rfl⟩
  obtain ⟨a,c⟩ := g.logic (y:=run x) (t:=0) (Screen.ordinary _ _ _ _)
  have z := Nine.copy (y:=run x) (t:=33) c (Screen.ordinary _ _ _ _)
  dsimp only
  rw [show b-7=b-41+34 by omega,show b-15=b-41+26 by omega,show b-22=b-41+19 by omega]
  exact ⟨a.read.1,c.read.1,z.read,(c.drive u v).read⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction
