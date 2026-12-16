import Rule30.QueueVetoUniformSlide

/-! A unit-stride Binary clock using the same initial age for all
labels of a given length. Every tap, including the generated head,
agrees with the shifted installation. -/
namespace Rule30.QueueVeto.Frontier.Uniform
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition

variable (w : Word) (b : Bool)

def endAt (n : Nat) := hubAt n-41*↑(arrival n)

def clock : Clock where
  x := line w b
  d := crown w.length
  P := 1
  E := epoch w.length
  B k := Copper.locate (line w b) (crown w.length) (endAt w.length) (1*2^k)
  H i l := by
    rw [Ruler.same (upper w b) _ _ l,upper _ _ _ l]
    exact moving w b 1 _ l
  L k := Copper.found (Copper.rewound (plate w b).1)
    (by have := (geometry w.length).2.2;unfold endAt hubAt cut Copper.port;omega)
    (by rw [Nat.one_mul];exact Parity.dyadic k)

theorem table : Queue.Binary.Loaded (clock w b) program := by
  have a : (List.ofFn fun i : Fin (Queue.Fast.raw program).length =>
      (1:Nat).testBit i.val)=Queue.Fast.raw program := by decide +kernel
  apply Eq.trans _ a
  unfold Queue.Binary.table
  apply congrArg List.ofFn
  funext i
  simp only [clock]
  rw [upper _ _ _ (by omega),header]

theorem row (t : Nat) : (clock w b).row t=frame (line w b) t := by
  rw [Clock.row,show (clock w b).P=1 from rfl,Nat.one_mul]
  rfl

theorem shared (t : Nat) :
    (clock w b).row (slot w b+t)=(sender fixed w b).row t := by
  rw [row,Ruler.add,clear,read]

private theorem same {c d : Clock} (a : c.P=1) (b : d.P=1) {s : Nat}
    (q : frame c.x s=d.x) (j : Nat) : c.tap j=d.tap j := by
  have v := Ruler.front (c.change j) s
  rw [Clock.row,a,Nat.one_mul,←Ruler.add,Nat.add_comm,Ruler.add,q] at v
  have u := d.change j
  rw [Clock.row,b,Nat.one_mul] at u
  exact v.unique u

theorem sameTap (j : Nat) : (clock w b).tap j=(sender fixed w b).tap j := by
  apply same (s:=slot w b) (c:=clock w b) (d:=sender fixed w b) rfl rfl
  simp only [clock,sender]
  exact clear w b

def instant (i : Nat) := slot w b+time w b i

theorem priced (i : Nat) (h : Valid w b i) :
    let s := current w b i
    s.phase=Queue.phase program (3*i) ∧
    (clock w b).E+instant w b i=age i s.tape ∧
    s.tape.length≤Queue.Binary.capacity (clock w b) 3 i := by
  obtain ⟨a,d,l⟩ := Queue.Binary.reaches (c:=sender fixed w b) rfl (lives w b i h)
  refine ⟨a,?_,?_⟩
  · change epoch w.length+(slot w b+time w b i)=_
    rw [←Nat.add_assoc,(aligned w b).1]
    exact d
  rw [Queue.Binary.capacity,show (clock w b).E=epoch w.length from rfl,space w b]
  rw [show (Queue.Fast.raw program).length=3 by decide] at l
  exact l

theorem commandAt (i : Nat) (h : Valid w b i) :
    let c := clock w b
    let t := instant w b i
    let s := current w b i
    State c s t ∧ (∀ j v, parse c 3 (c.row t) j v=true ↔ i=j ∧ v=s.tape) := by
  obtain ⟨a,d,l⟩ := priced w b i h
  exact ⟨⟨_,a,d,by rw [show (Queue.Fast.raw program).length=3 by decide];exact l⟩,
    Queue.Binary.parsed _ d l⟩

end Rule30.QueueVeto.Frontier.Uniform
