import Rule30.TwoSixValveEchoCarry

/-!
Forward two zero flags from the first output digit to the next
instruction. After the first instruction no new phase search
is needed to choose a branch, even after a contact edit.
-/
namespace Rule30.Two.Six.Valve.Echo
open Relay (Live Port Stage stage station)
open Ray (Table)
open Ray.Field (Board)
open Log (Entry)

structure Flags where
  x : Bool
  y : Bool

def Flags.get (f : Flags) (x : Bool) := if x then f.x else f.y

def flags (v : Port) (e : Bool) : Flags :=
  let b := read v e
  ⟨b,v.hi || (v.mi ^^ b)⟩

variable {m : Nat} {s : Board} {p : Table m} {z : Entry m}

def Correct (f : Flags) (z : Entry m) :=
  ∀ x, f.get x=zero (data z.2 0) x

theorem correct (h : Live s p z) (e : Bool) :
    Correct (flags (station s).out e) (Relay.next p z e) := by
  have a := loaded h
  have l := (h.ready.data.ok.step p).2 0
  have g := (h.ready.data.ok.step p).1
  intro x
  rw [flags,output,a.low,a.middle,a.high]
  simp only [Relay.next,Relay.adjust]
  generalize (Finite.step p z).2=xs at g l ⊢
  cases xs with
  | nil => simp at g
  | cons i xs =>
    exact (show ∀ d : Fin 6, ∀ e x : Bool,
      let b := d.val.testBit 0 ^^ e
      (Flags.mk b (d.val.testBit 2 || (d.val.testBit 1 ^^ b))).get x=
        zero (Relay.value d.val e) x by decide) ⟨i,l⟩ e x

def reuse (s : Board) (f : Flags) :=
  let m := Log.arity s
  let o := Ray.ROM.length m
  let q := Log.current s o m
  let op := Ray.ROM.decode s.read m q.1
  let t := choose q.1 op (f.get (Ray.selects op))
  let b := Log.send (Log.write s o 6) o (List.replicate t.1.val 6)
  stage b o t.2 (Log.limit s o-q.2.length) (q.2.length-1)

theorem same {f : Flags} (h : Live s p z) (b : Correct f z) :
    reuse s f=station s := by
  have a := h.ready
  rw [reuse,station,a.arity,Relay.connect,Valve.continued a h.head,chosen a h.head]
  simp only [info a,a.data.read,a.table,b _,selection]

structure Engine where
  board : Board
  saved : Flags

def issue (q : Stage) (e : Bool) : Engine := ⟨q.run e,flags q.out e⟩
def start (s : Board) (e : Bool) := issue (station s) e
def step (v : Engine) (e : Bool) := issue (reuse v.board v.saved) e

structure Valid (v : Engine) (p : Table m) (z : Entry m) : Prop where
  active : Live v.board p z
  saved : Correct v.saved z

theorem begin_at (h : Live s p z) (e : Bool) : Valid (start s e) p (Relay.next p z e) :=
  ⟨((Relay.cycle h).feedback e).1,correct h e⟩

variable {v : Engine}

theorem Valid.use (h : Valid v p z) (e : Bool) : step v e=start v.board e := by
  rw [step,same h.active h.saved]
  rfl

theorem Valid.forward (h : Valid v p z) (e : Bool) :
    Valid (step v e) p (Relay.next p z e) := by
  rw [h.use]
  exact begin_at h.active e

theorem Valid.agree (h : Valid v p z) (e : Bool) :
    (step v e).board=Relay.step v.board e := by
  rw [h.use]
  rfl

theorem Valid.run (h : Valid v p z) (es : List Bool) :
    Valid (es.foldl step v) p (es.foldl (Relay.next p) z) ∧
      (es.foldl step v).board=es.foldl Relay.step v.board := by
  induction es generalizing v z with
  | nil => exact ⟨h,rfl⟩
  | cons e es ih =>
    have a := ih (h.forward e)
    rw [h.agree] at a
    exact a

def advance (v : Engine) := step v false

theorem Valid.orbit (h : Valid v p z) (n : Nat) :
    (iterateSource advance v n).board=iterateSource ALU.dispatch v.board n := by
  induction n generalizing v z with
  | zero => rfl
  | succ n ih =>
    rw [iterateSource,advance,ih (h.forward false),h.agree,(Relay.cycle h.active).normal,
      iterateSource]

theorem trace (h : Live s p z) (n : Nat) :
    (iterateSource advance (start s false) n).board=iterateSource ALU.dispatch s (n+1) := by
  rw [(begin_at h false).orbit,iterateSource]
  exact congrArg (fun t => iterateSource ALU.dispatch t n) (Relay.cycle h).normal

end Rule30.Two.Six.Valve.Echo
