import Rule30.DoubleTapePentRadixRegisterRead
import Rule30.DoubleTapePentFiveDetector

/-!
Every pass accepts the serial pair and has six commands left.
Three map keys select the instruction. The unused stream after
a return is the same for all four possible serial inputs.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Register
open Two.Feedback Control Routing.Op
open Five.Guarded (after_after)
open Five.Device (key)
set_option Elab.async false

abbrev Keys := Five.Maps.Key × Five.Maps.Key × Five.Maps.Key
abbrev Program := Nat → Keys

def route (k : Keys) := (key k.1).seq ((key k.2.1).seq (key k.2.2))
def result (k : Keys) (q : Bits) := decode ((route k).action (number q))
def loop (k : Keys) : Loop := ⟨device.seq (route k)⟩
def script (p : Program) : Stream := fun i => loop (p i)
def seed (p : Program) (s : State) := Stream.input (script p) s
def stock (p : Program) (i : Nat) := Stream.tape (script p) (i+1)
def supplyAt (p : Program) (i : Nat) :=
  Dense.load (route (p i)).tape (supply 464 (stock p i))
def Ready (p : Program) (i : Nat) (x : Row) (s : State) :=
  Stream.Ready (script p) i x s

def keep : Keys := (2,8,0)
def swap : Keys := (4,1,1)
def parity : Keys := (3,3,5)
def copy : Keys := (5,4,7)
def tag : Block → Keys
  | .empty => (7,1,4)
  | .zero => (4,8,1)
  | .one => (2,5,4)
  | .both => (1,5,2)
def store (q : Bits) : State := [0,4,2,3][idx q]!

theorem read_store (q : Bits) : pins (store q)=q := by
  rcases q with ⟨a,b⟩;decide +revert +kernel

theorem actions (q : Bits) :
    result keep q=store q ∧ result swap q=store (q.2,q.1) ∧
    result parity q=store (q.2,q.1 ^^ q.2) ∧ result copy q=store (q.2,q.2) := by
  rcases q with ⟨a,b⟩;cases a <;> cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem appendant (r q : Block) : result (tag r) (pins q.phase)=(r.step q).phase := by
  cases r <;> cases q <;> rfl

theorem next (k : Keys) (s : State) : (loop k).next s=result k (pins s) := rfl
theorem regular (p : Program) : Flash.Regular 10 (script p) := fun _ => rfl

variable {p : Program} {s : State} {i : Nat} {x y : Row} {q : Bits}

theorem Ready.entry (h : Ready p i x s) :
    Released (run x 533) (supplyAt p i) (label s) := by
  have z : Stream.Ready (script p) i x s := h
  have a := Loop.released (p:=script p i) z.prepared z.2
  rw [Loop.drift,regular p i] at a
  change (device.seq (route (p i))).Live (port x 41)
    (supply 464 (stock p i)) (label s) at a
  have e : port x 41=shift (run x 533) (-248) := by
    rw [at533]
    funext j
    rw [Five.Guarded.after,shift,Ruler.frame,shift]
    congr 1;omega
  rw [e] at a
  exact a.split.1

theorem Ready.pair (h : Ready p i x s) :
    run x 545 (-253)=(pins s).1 ∧ run x 545 (-250)=(pins s).2 := by
  have u := h.entry.pending
  rw [←run_add] at u
  exact u

theorem Ready.first (h : Ready p i x s) :
    First (run x 555) (supplyAt p i) (pins s) := by
  have u := h.entry.first
  rw [←run_add] at u
  exact u

theorem Last.answer (h : Last x (supplyAt p i) q) :
    PeriodTest.Answer (run x 104) (stock p i) (result (p i) q) := by
  have c := (route (p i)).run h.packet
  change Five.Held (Recurrent.frame _ 6) _ _ at c
  have e (w : Row) :
      Recurrent.frame (shift (run w 26) (-272)) 6=shift (run w 104) (-308) := by
    funext j
    change run (fun k => run w 26 (k-272)) 78 (j-36)=run w 104 _
    rw [Recurrent.translate,←run_add]
    congr 1;omega
  rw [e] at c
  rw [PeriodTest.Answer,result,encode_decode]
  exact c

theorem Last.send (h : Last x (supplyAt p i) q) :
    Ready p (i+1) (run x 6007) (result (p i) q) := by
  have e := Pent.send (q:=result (p i) q) (d:=464) (y:=stock p i) h.answer
  dsimp only at e
  rw [PeriodTest.align,Three.Cards.run_after,after_after,after_after,
    show 104+(0+(455+Quad.time 464))=6007 by rfl,
    show 104+(308+(611+Quad.cells 464))=6007 by rfl,←Three.Cards.run_after] at e
  exact e

theorem Ready.write (h : Ready p i x s) (q : Bits) :
    Ready p (i+1) (run (Register.write (run x 555) q) 6007) (result (p i) q) :=
  (h.first.enter q).send

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Register
