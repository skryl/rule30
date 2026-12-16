import Rule30.TagRelayApexPinRetryDrop
import Rule30.TagRelayApexTagLatch

/-! Six genuine steps of the stationary ε, ε, 011 machine decide
eventual emptiness on its sixteen-word closed family. A fixed
instruction transfers the result to the repeating sender. -/
namespace Rule30.TagRelay.Apex.Pin.Retry.Live
open HiddenTile.Holly.Home.Sixteen (Nibble Ready place placed)
open Recurrent (toggle)

def Halts (i : Nibble) := ∃n,Tag.reaches i n=[]
def result (i : Nibble) := decide (Tag.position i 6=5)

private theorem periodic (i : Nibble) (n : Nat) :
    Tag.position i (6+n+3)=Tag.position i (6+n) := by
  induction n with
  | zero => decide +revert +kernel
  | succ n ih =>
    have f : Tag.move (6+n+3)=Tag.move (6+n) := by
      unfold Tag.move Tag.program
      rw [Tag.same]
    rw [show 6+(n+1)+3=6+n+3+1 by omega,Tag.next,ih,f]
    rfl

private theorem complete (i : Nibble) (n : Nat) :
    Tag.position i n=5 → Tag.position i 6=5 := by
  suffices ∀k t : Nat,t≤k → Tag.position i t=5 → Tag.position i 6=5 from
    this n n (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro t h
    rw [show t=0 by omega]
    decide +revert +kernel
  | succ k ih =>
    intro t h
    by_cases l : t<9
    · have p : ∀j : Nibble,∀r : Fin 9,Tag.position j r.val=5 → Tag.position j 6=5 :=
        by decide +kernel
      exact p i ⟨t,l⟩
    rw [show t=6+(t-9)+3 by omega,periodic]
    exact ih _ (by omega)

theorem correct (i : Nibble) : result i=true ↔ Halts i := by
  rw [result,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨6,(Tag.empty i 6).mp h⟩
  rintro ⟨n,h⟩
  exact complete i n ((Tag.empty i n).mpr h)

def select (i : Nibble) := encode (source (decide (i=5)))
def control := (Bridge.compile select).tape (Serial.tape relay 0)
def commands (n : Nat) := Stream.take Tag.program 0 n
def west := Sequence.lay (commands 6) control
def board (i : Nibble) := place west i

variable {x : Row} {i : Nibble}

theorem supplied (i : Nibble) : Ready (board i) west i := placed _ _

theorem same (i j : Nibble) (k : Int) (h : k<0) : board i k=board j k :=
  ((supplied i).base _ h).trans ((supplied j).base _ h).symm

private theorem size (n : Nat) : Sequence.size (commands n)=17380*n :=
  (Stream.clock_eq Tag.program n).symm.trans (Tag.clock n)

private theorem eval (i : Nibble) (n : Nat) :
    Sequence.eval (commands n) i=Tag.position i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : commands (n+1)=commands n++[Tag.program n] := by
      rw [commands,Stream.take_add]
      simp [commands,Stream.take]
    rw [h,Sequence.eval_append,ih,Tag.next]
    rfl

/-- The input word supplies the phase only. All western instructions
are common, including the point at which the sender is connected. -/
theorem connected (g : Ready x west i) :
    Prepared (run x 645958) (result i) := by
  have a := Sequence.send (cs:=commands 6) (y:=control) g
  rw [size,eval] at a
  have u := Bridge.update select (y:=Serial.tape relay 0) a
  rw [←run_add] at u
  exact u

theorem train_at (g : Ready x west i) (n : Nat) :
    block (pin (run x 645958)) (n+1)=(if result i then flag else data false) ∧
    (run x (645958+tick (5*(n+1)+4)) 42512=true ↔ Halts i) := by
  have q := train (connected g) n
  refine ⟨q.1,?_⟩
  rw [run_add]
  change pin (run x 645958) (5*(n+1)+4)=true ↔ _
  rw [q.2,correct]

/-- The last print on initial 011 can instead erase its append.
Changing just the live decision site then starts the sender, while
the ordinary queue keeps its nonempty three-step cycle. -/
def edit (x : Row) := toggle (run x 103892) 168

theorem single (x : Row) (j : Int) :
    edit x j≠run x 103892 j ↔ j=168 := Recurrent.toggle_one _ _ _

theorem switches (g : Ready x west 3) :
    run x 103892 168=false ∧ Prepared (run x 645958) false ∧
    Prepared (run (edit x) 542066) true := by
  have v : commands 6=commands 5++[Tag.program 5] := rfl
  rw [west,v,Sequence.lay_append] at g
  have h := Sequence.send (cs:=commands 5) (y:=Sequence.lay [Tag.program 5] control) g
  rw [size,eval,show Tag.position 3 5=Tag.Latch.input true by decide +kernel] at h
  have z := Tag.Latch.gate (b:=true) (y:=control) h
  have a := Bridge.update select (y:=Serial.tape relay 0) z.2.1
  have b := Bridge.update select (y:=Serial.tape relay 0) z.2.2
  have q := z.1
  rw [←run_add] at q
  rw [←run_add,←run_add] at a
  rw [←run_add,←run_add] at b
  exact ⟨q,a,b⟩

theorem alternate (g : Ready x west 3) (n : Nat) :
    block (pin (run x 645958)) (n+1)=data false ∧
    block (pin (run (edit x) 542066)) (n+1)=flag := by
  have h := switches g
  exact ⟨(train h.2.1 n).1,(train h.2.2 n).1⟩

end Rule30.TagRelay.Apex.Pin.Retry.Live
