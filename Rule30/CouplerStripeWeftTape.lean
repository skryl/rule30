import Rule30.CouplerStripeDockResult

/-! Move one site west each tick. Two operands arrive at the
front, the state bit advances, and the entire remaining tape evolves
under the same physical rule. -/
namespace Rule30.WriteChain.Weft
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Dock (current turn shift slot)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

abbrev Tape := Nat → Bool
abbrev Program := List Bits

def tape (x : Row) (j : Int) : Tape := fun i => x (j+↑i)
def gate (p : Bits) (z : Bool) := p.1 ^^ (p.2 || z)

def act (p : Bits) (w : Tape) : Tape
  | 0 => gate p (w 0)
  | 1 => p.2 ^^ (w 0 || w 1)
  | j+2 => w j ^^ (w (j+1) || w (j+2))

def applyAll : Program → Tape → Tape
  | [],w => w
  | p::ps,w => applyAll ps (act p w)

def fold : Program → Bool → Bool
  | [],z => z
  | p::ps,z => fold ps (gate p z)

theorem answer (ps : Program) (w : Tape) :
    applyAll ps w 0=fold ps (w 0) := by
  induction ps generalizing w with
  | nil => rfl
  | cons p ps ih => rw [applyAll,ih,fold];rfl

theorem update {x : Row} {j : Int} {p : Bits}
    (a : x (j-2)=p.1) (b : x (j-1)=p.2) :
    tape (step x) (j-1)=act p (tape x j) := by
  funext i
  match i with
  | 0 =>
    rw [tape,Int.natCast_zero,Int.add_zero,step,Int.sub_add_cancel,
      show j-1-1=j-2 by omega,a,b,act,tape,Int.natCast_zero,Int.add_zero]
    rfl
  | 1 =>
    rw [tape,show j-1+↑(1:Nat)=j by omega,step,b,act,tape,tape,Int.natCast_zero,Int.add_zero]
    rfl
  | n+2 =>
    rw [tape,step,act,tape,tape,tape,
      show j-1+↑(n+2:Nat)-1=j+↑n by omega,
      show j-1+↑(n+2:Nat)+1=j+↑(n+2:Nat) by omega,
      show j-1+↑(n+2:Nat)=j+↑(n+1:Nat) by omega]
    rfl

def instruction (f : Bool → Bool) : Bits := (!f true,decide (f false=f true))

theorem realize (f : Bool → Bool) (x : Bool) : gate (instruction f) x=f x := by
  unfold gate instruction
  dsimp only
  cases x <;> cases h : f true <;> cases e : f false <;> rfl

def compile (f : Bool → Bool → Bool) (v : Word) := v.map (fun d => instruction (f d))

theorem serial (f : Bool → Bool → Bool) (v : Word) (x : Bool) :
    fold (compile f v) x=v.foldl (fun z d => f d z) x := by
  induction v generalizing x with
  | nil => rfl
  | cons b v ih =>
    change fold (instruction (f b)::compile f v) x=_
    rw [fold,realize,ih];rfl

end Rule30.WriteChain.Weft
