import Rule30.QueueVetoParityBoard

/-! The retained rays carry actual Binary commands before the
reservation. The strobe is part of the calibration and remains
fixed throughout a run. -/
namespace Rule30.QueueVeto.Parity
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)

variable (w : Word) (b : Bool)

def boundary := station w b-41*↑(date w b)

def sender : Clock where
  x := bare w b
  d := 0
  P := stride w b
  E := entry w b
  B j := Copper.locate (bare w b) 0 (boundary w b) (stride w b*2^j)
  H i l := by
    rw [Ruler.same (header w b) _ _ l,header _ _ _ l]
    have h := ref.fixed (stride w b) i l
    rw [Clock.row,show ref.P=1 from rfl,Nat.one_mul] at h
    exact h
  L j := Copper.found (Copper.rewound (signal w b).1.1)
    (by have := limit w;unfold boundary station Copper.port;omega) (nonzero w b j)

theorem loaded : Queue.Binary.Loaded (sender w b) program := by
  have a : (List.ofFn fun i : Fin (Queue.Fast.raw program).length =>
      (1:Nat).testBit i.val)=Queue.Fast.raw program := by decide +kernel
  apply Eq.trans _ a
  unfold Queue.Binary.table
  apply congrArg List.ofFn
  funext i
  simp only [sender]
  rw [header w b _ (by omega),top]

theorem oddStride : stride w b%2=1 := by have := step w b;omega

theorem tap (j : Nat) (l : j≤cursor w+1) : (sender w b).tap j=ref.tap j := by
  have k : pin w≤ref.tap j := by
    rcases Nat.eq_or_lt_of_le l with rfl|e
    · exact Int.le_refl _
    exact Int.le_of_lt (ref.decreasing e)
  have h : Rightmost ((sender w b).row (2^j)) (sender w b).x (ref.tap j) := by
    simp only [Clock.row,sender]
    constructor
    · rw [retain _ _ _ _ k,Nat.mul_comm (stride w b),ref.stride,oddStride,
        decide_eq_true (by decide),Bool.xor_true,bare,Copper.plug,Copper.upper _ _ _ _ _ k,
        initial]
      simp
    intro i hi
    rw [retain _ _ _ _ (by omega),Nat.mul_comm (stride w b),ref.periodic _ _ _ _ hi,
      bare,Copper.plug,Copper.upper _ _ _ _ _ (by omega),initial]
  exact ((sender w b).change j).unique h

def time := elapsed program (input w b)
def physical (i : Nat) := stride w b*time w b i
def activation := physical w b (cursor w)

theorem move (i : Nat) (h : live program (input w b) (i+1)) :
    let c := sender w b
    let u := time w b i
    let s := current w b i
    State c s u ∧ parse c 3 (c.row u) i s.tape=true ∧
    ∃ j,0<j ∧ (∀ d,Move c [2,1] (c.row u) d ↔ d=j) ∧
      u+j=time w b (i+1) ∧ State c (CTS.next s) (u+j) :=
  Queue.Binary.move (loaded w b) rfl h

theorem generatedRead :
    let k := cursor w
    let c := sender w b
    let u := time w b k
    State c (current w b k) u ∧
    parse c 3 (c.row u) k (rest w b)=true ∧
    ∃ j,0<j ∧ (∀ d,Move c [2,1] (c.row u) d ↔ d=j) ∧
      u+j=time w b (k+1) ∧ State c (CTS.next (current w b k)) (u+j) := by
  have l : cursor w≤finish w.length := by have := small w;omega
  have q := move w b (cursor w) (fun i h => alive w b i (by omega))
  dsimp only at q ⊢
  rw [reached,tape] at q
  rw [reached]
  exact q

theorem priced :
    entry w b+time w b (cursor w)=age (cursor w) (rest w b) := by
  have l : cursor w≤finish w.length := by have := small w;omega
  have h := (Queue.Binary.reaches (c:=sender w b) (p:=program) (w:=input w b)
    (k:=cursor w) rfl (fun i a => alive w b i (by omega))).2.1
  change entry w b+time w b (cursor w)=age (cursor w) (current w b (cursor w)).tape at h
  rwa [reached,tape] at h

theorem activateShape :
    Shape (cursor w) (stride w b*entry w b+activation w b) b := by
  rw [activation,physical,←Nat.mul_add,priced]
  exact codeShape (step w b) b ((!b)::false::copies (padding w))

theorem raw :
    (sender w b).row (time w b (cursor w)) ((sender w b).tap (cursor w+1))=bit w b := by
  rw [tap w b _ (Nat.le_refl _)]
  exact aligned w b _ (activateShape w b)

end Rule30.QueueVeto.Parity
