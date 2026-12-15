import Rule30.DoubleRelayFramePairFuture

/-!
An X turn has two active instructions. The sign produced during
DECX reaches the next PC, selecting either INCY or a successful
DECY. Its own opposite sign feeds later X turns and the Y bank.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Pair
open Wire (At Tape site flow)
open Fixed (Bits)
open Recurrent (toggle)

def pending (ds : Tape) : Tape := [2,0,0,0]++ds
def first (ds : Tape) : Tape := 0::pending ds
def turnHead (m : Nat) (ds : Tape) := site m (Task.turn.record++ds).length
def edit (s : Int) (x : Row) := toggle (run x 89) (s-61)

structure Payment (m : Nat) (x : Row) (q : Bool) (n : Nat) (ps : List Task)
    (bs : Bits) (b l : Bool) : Prop where
  bit : x (site m (pending (rest ps bs b l)).length)=q
  live : Live (payment q n (weight bs b l)) x
  opcode : code (payment q n (weight bs b l)).pc=
    if q then .decY (.probe false) (.probe false) else .incY (.probe true)
  testResult : result (payment q n (weight bs b l))=(if q then some false else none)
  step : advance (payment q n (weight bs b l))=test (!q) n (weight bs b l)
  written : run x 11 (site m (pending (rest ps bs b l)).length-7)=(!q)
  charged : At m (run x 52) (rest ps bs b l) (!q)
  continuation : Future m (run x 52) (!q) n ps bs b l

variable {m n : Nat} {x : Row} {ds : Tape} {q b l : Bool} {ps : List Task} {bs : Bits}

theorem pay (e : bs=[] ∨ Frame.Peak bs) (t : Many .turn n ps)
    (h : At m x (pending (rest ps bs b l)) q) : Payment m x q n ps bs b l := by
  have a := consume (ds:=[2,0,0,0]) (rs:=rest ps bs b l) h
  rw [show flow [2,0,0,0] q=(!q) by cases q <;> rfl] at a
  have g := future e t a
  refine ⟨h.bit,Live.paying h g.live,?_,?_,paymentStep _ _ _,?_,a,g⟩
  · cases q <;> rfl
  · cases q <;> rfl
  exact h.wrote.trans (by cases q <;> rfl)

theorem openTurn (h : At m x (Task.turn.record++ds) q) :
    At m (run x 78) (first ds) q := by
  rw [Task.record,List.append_assoc] at h
  have a := consume h
  rw [clear _ _ q] at a
  exact a

theorem positions (m : Nat) (ds : Tape) :
    let s := turnHead m ds
    site m (first ds).length=s-54 ∧
      site m (pending ds).length=s-63 ∧ site m ds.length=s-99 ∧ s-61≠2 := by
  have u := Window.pinLarge (Wire.horizon m)
  unfold turnHead first pending
  simp only [List.length_append,cost,List.length_cons,List.length_nil]
  unfold site Window.center
  omega

theorem received (h : At m x (Task.turn.record++ds) q) :
    At m (run x 91) (pending ds) q := by
  rw [show 91=78+13 by decide,run_add]
  exact (openTurn h).copy

theorem altered (h : At m x (Task.turn.record++ds) q) :
    At m (run (edit (turnHead m ds) x) 2) (pending ds) (!q) := by
  have a := (openTurn h).force
  rw [Wire.copy,Wire.changed,←first,←run_add,(positions m ds).1,
    show turnHead m ds-54-7=turnHead m ds-61 by omega] at a
  exact a

theorem selected (h : At m x (Task.turn.record++ds) q) :
    let s := turnHead m ds
    x s=q ∧ run x 89 (s-61)=q ∧ run x 91 (s-63)=q ∧
      run x 102 (s-70)=(!q) ∧ run x 143 (s-99)=(!q) := by
  have e := positions m ds
  have a := (openTurn h).wrote
  have p := (received h).bit
  have f := (received h).wrote
  have g := (move h).bit
  rw [Wire.sign,←first,e.1,←run_add,Wire.copy,
    show turnHead m ds-54-7=turnHead m ds-61 by omega] at a
  rw [e.2.1] at p
  change Wire.sign _ (site m (pending ds).length)=_ at f
  rw [Wire.sign,←run_add,e.2.1,show turnHead m ds-63-7=turnHead m ds-70 by omega,
    show OutPort.sign 2 q=(!q) by cases q <;> rfl] at f
  rw [e.2.2.1] at g
  exact ⟨h.bit,a,p,f,g⟩

theorem toggleTurn (e : bs=[] ∨ Frame.Peak bs) (t : Many .turn n ps)
    (h : At m x (Task.turn.record++rest ps bs b l) q) :
    let ds := rest ps bs b l
    let s := turnHead m ds
    let z := edit s x
    run x 89 (s-61)=q ∧ z (s-61)=(!q) ∧
    Payment m (run x 91) q n ps bs b l ∧ Payment m (run z 2) (!q) n ps bs b l ∧
    Frame.Different (run x 143) (run z 54) (s-99) := by
  have v := (selected h).2.1
  have a := pay e t (received h)
  have g := pay e t (altered h)
  have d := Frame.agreement a.charged g.charged
  rw [←run_add,←run_add,(positions m _).2.2.1] at d
  refine ⟨v,?_,a,g,d⟩
  rw [edit,toggle,if_pos rfl,v]

end Rule30.Two.Feedback.Five.Watch.Fold.Pair
