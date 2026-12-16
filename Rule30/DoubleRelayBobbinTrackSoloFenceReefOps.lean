import Rule30.DoubleRelayBobbinTrackSoloFenceReefMux
import Rule30.RoutingTape

/-! Four nine-cell control words give ternary instructions on three adjacent sites. A fifth control loads an arbitrary three-input multiplexer in six ticks. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

open Routing Packet
namespace Script
set_option maxHeartbeats 800000

/-- Three ternary words, in increasing site order 000, 001 and 011. -/
inductive Token
  | gap | high | low
  deriving Repr,DecidableEq
open Token

def code : Token → Nat
  | gap => 0
  | high => 4
  | low => 6

def bit (s : Token) := decide (s=high)
def token (b : Bool) := if b then high else low

@[simp] theorem truth (b : Bool) : bit (token b)=b := by cases b <;> decide

inductive Cmd
  | flag | swap | keep | cycle | select
  deriving Repr,DecidableEq
open Cmd

def op : Cmd → Routing.Op
  | flag => ⟨6,9,0x80,5⟩
  | swap => ⟨6,9,0x85,5⟩
  | keep => ⟨6,9,0x1ba,5⟩
  | Cmd.cycle => ⟨6,9,0x1f1,6⟩
  | select => ⟨6,9,0x11e,5⟩

def applyTo : Cmd → Token → Token
  | flag,gap | flag,high => gap
  | flag,low => high
  | swap,gap => low
  | swap,high => high
  | swap,low => gap
  | keep,gap | keep,high => gap
  | keep,low => low
  | Cmd.cycle,gap => high
  | Cmd.cycle,high => low
  | Cmd.cycle,low => gap
  | select,q => token (bit q)

def eval : List Cmd → Token → Token
  | [],s => s
  | c::cs,s => eval cs (applyTo c s)

theorem append (u v : List Cmd) (s : Token) : eval (u++v) s=eval v (eval u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons c u ih => rw [List.cons_append,eval,eval,ih]

def atSite (x : Row) (d : Int) : Row := fun i => x (d+i)
def Holds (x : Row) (d : Int) (q : Token) := Has (atSite x d) 0 3 (code q)

theorem safe (c : Cmd) : (op c).Safe := by
  cases c <;> constructor <;> decide +kernel

theorem time (c : Cmd) : (op c).ticks=6 := by cases c <;> rfl
theorem width (c : Cmd) : (op c).width=9 := by cases c <;> rfl

private theorem maps (c : Cmd) (q : Token) :
    ∀b : Fin (2^(op c).reach),(op c).gate 3 (code q) (code (applyTo c q)) b.val=true := by
  cases c <;> cases q <;> decide +kernel

theorem location (x : Row) (d : Int) (t : Nat) (i : Int) :
    run (atSite x d) t i=run x t (d+i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih,show d+(i-1)=d+i-1 by omega,Int.add_assoc]

theorem turn (c : Cmd) (x : Row) (d : Int) :
    (op c).turn (atSite x d)=atSite (run x 6) (d-3) := by
  funext i
  rw [Routing.Op.turn,time,width,location,atSite,show d+(i+↑(6:Nat)-↑(9:Nat))=d-3+i by omega]

variable {x : Row} {d : Int} {q : Token} {c : Cmd}

theorem Holds.after (p : (op c).Present (atSite x d)) (h : Holds x d q) :
    Holds (run x 6) (d-3) (applyTo c q) := by
  rw [Holds,←turn c]
  exact Routing.Op.act (safe c) p h (maps c q)

theorem Holds.out (h : Holds x d q) : result x d=bit q := by
  have k (i : Nat) (l : i<3) : x (d+i)=(code q).testBit i := by
    simpa [atSite] using (h i l).symm
  rw [result,show x d=(code q).testBit 0 by simpa using k 0 (by decide),
    show x (d+1)=(code q).testBit 1 from k 1 (by decide),
    show x (d+2)=(code q).testBit 2 from k 2 (by decide)]
  cases q <;> decide

private def pins (a b c : Bool) := a.toNat + 2*b.toNat + 4*c.toNat

private theorem mux : ∀a b c : Bool, ∀z : Fin (2^(op select).reach),
    (op select).gate 3 (pins a b c) (code (token (gate a b c))) z.val=true := by
  decide +kernel

theorem capture (p : (op select).Present (atSite x d)) :
    Holds (run x 6) (d-3) (token (result x d)) := by
  have g : Has (atSite x d) 0 3 (pins (x d) (x (d+1)) (x (d+2))) := by
    intro i l
    have w : ∀a b c : Bool, ∀r : Fin 3, (pins a b c).testBit r.val =
        if r.val=0 then a else if r.val=1 then b else c := by decide +kernel
    rw [w _ _ _ ⟨i,l⟩]
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> simp [atSite]
  rw [Holds,←turn select]
  exact Routing.Op.act (safe select) p g (mux _ _ _)

end Script

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
