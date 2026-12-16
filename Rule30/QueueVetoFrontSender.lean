import Rule30.QueueVetoFrontBoard

/-! Both installations are themselves Binary clocks with
unit stride. All addresses up to the real second generated
head agree with those of the preloaded train. -/
namespace Rule30.QueueVeto.Frontier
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

variable (p : Route) (w : Word) (b : Bool)

def boundary := station p w b-41*↑(p w b).tick

def sender : Clock where
  x := bare p w b
  d := crown w.length
  P := 1
  E := entry w b
  B k := Copper.locate (bare p w b) (crown w.length) (boundary p w b) (1*2^k)
  H i l := by
    rw [Ruler.same (rail w b (kept p w b)) _ _ l,rail _ _ (kept p w b) _ l]
    exact moving w b 1 _ l
  L k := Copper.found (Copper.rewound (signal p w b).1.1)
    (by have := (p w b).below;have := upper w b;unfold boundary station Copper.port;omega)
    (by rw [Nat.one_mul];exact Parity.dyadic k)

theorem table : Queue.Binary.Loaded (sender p w b) program := by
  have a : (List.ofFn fun i : Fin (Queue.Fast.raw program).length =>
      (1:Nat).testBit i.val)=Queue.Fast.raw program := by decide +kernel
  apply Eq.trans _ a
  unfold Queue.Binary.table
  apply congrArg List.ofFn
  funext i
  simp only [sender]
  rw [rail _ _ (kept p w b) _ (by omega),header]

theorem read (t : Nat) : (sender p w b).row t=frame (bare p w b) t := by
  rw [Clock.row,show (sender p w b).P=1 from rfl,Nat.one_mul]
  rfl

theorem tap (k : Nat) (l : k≤rank w.length) :
    (sender p w b).tap k=(ref w b).tap k := by
  let c := ref w b
  have z : pin w b≤c.tap k := by
    rcases Nat.eq_or_lt_of_le l with rfl|e
    · exact Int.le_refl _
    exact Int.le_of_lt (c.decreasing e)
  have v := Ruler.front ((sender p w b).change k) (beginAt w b)
  rw [read,←Ruler.add,Nat.add_comm] at v
  have g : Rightmost (frame (bare p w b) (beginAt w b+2^k)) (frame (bare p w b) (beginAt w b))
      (c.tap k) := by
    have u := c.change k
    rw [Clock.row,show c.P=1 from rfl,Nat.one_mul] at u
    have a (i : Int) (h : pin w b≤i) :
        frame (bare p w b) (beginAt w b) i=train w b i := by
      rw [Ruler.same (kept p w b) _ _ h,installed]
    constructor
    · rw [loaded w b (kept p w b) _ _ z,a _ z]
      exact u.1
    intro i h
    rw [loaded w b (kept p w b) _ _ (by omega),a _ (by omega)]
    exact u.2 i h
  exact v.unique g

theorem move (i : Nat) (h : live program (data w b) (i+1)) :
    let c := sender p w b
    let u := time w b i
    let s := current w b i
    State c s u ∧ parse c 3 (c.row u) i s.tape=true ∧
    ∃ j,0<j ∧ (∀ d,Move c [2,1] (c.row u) d ↔ d=j) ∧
      u+j=time w b (i+1) ∧ State c (CTS.next s) (u+j) :=
  Queue.Binary.move (table p w b) rfl h

theorem raw :
    (sender p w b).row (activation w b) ((sender p w b).tap (rank w.length))=bit w b := by
  rw [read,tap _ _ _ _ (Nat.le_refl _)]
  exact active w b (kept p w b)

theorem genuine :
    let k := command w.length
    let c := sender p w b
    let u := activation w b
    State c (current w b k) u ∧
    parse c 3 (c.row u) k (Parity.result (bit w b))=true ∧
    c.row u (c.tap (k+1))=bit w b ∧
    ∃ j,0<j ∧ (∀ d,Move c [2,1] (c.row u) d ↔ d=j) ∧
      u+j=time w b (k+1) ∧ State c (CTS.next (current w b k)) (u+j) := by
  obtain ⟨a,g,z⟩ := move p w b _ (alive w b)
  rw [completed] at g
  exact ⟨a,g,raw p w b,z⟩

end Rule30.QueueVeto.Frontier
