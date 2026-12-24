import Rule30.BobbinRelayRailTwinStageTurnGatedParityReturnDecode

/-!
The entire physical orbit is a translated suffix of the marked word orbit.
Constructing the witness does not require an edit at any later tick.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Tape} {n j : Nat} {b c : Bool}

theorem shift (y : Row) (d : Int) (t : Nat) (i : Int) :
    Rule30.run (fun v => y (v+d)) t i=Rule30.run y t (i+d) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih,ih,ih,
      show i-1+d=i+d-1 by omega,show i+1+d=i+d+1 by omega]

theorem move (x : Tape) (t : Nat) (i : Int) :
    Rule30.run (RingScan.row x) t i=RingScan.row (steps x t) (i-↑t) := by
  change _=if i-↑t>0 then false else steps x t (-(i-↑t)).toNat
  split
  · rename_i h
    have z := Cascade.ahead _ 0 (RingScan.blank x) t (↑t-i) (by omega)
    rw [Cascade.frame,show (0:Int)+↑t-(↑t-i)=i by omega] at z
    exact z
  rw [←actual]
  congr 1
  omega

theorem front (x : Tape) (t : Nat) : steps x t 0=x 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [steps,push,ih]

theorem initialBit (x : Tape) (t : Nat) : passes x t 0=x 0 := by
  rw [←front (passes x t) t,cancel]

def delay (j : Nat) (b c : Bool) := age j b c-28
def offset (j : Nat) (b c : Bool) := delay j b c+909+(pick j b c).ray
def original (x : Tape) (j : Nat) (b c : Bool) := passes (steps x 28) (age j b c)
def anchor (x : Tape) (n j : Nat) (b c : Bool) :=
  block (original x j b c) (n+1315+(pick j b c).ray+1)

structure Ascent (y : Row) (u : Text) (d o : Nat) : Prop where
  root : Mark u
  same : ∀t z,Rule30.run y t z=Rule30.run (WriteChain.Strip.seed u) (d+t) (z+↑o)

theorem restore (a : 2≤j) :
    steps (original x j b c) (delay j b c)=x := by
  have g : age j b c=28+delay j b c := by unfold delay age;omega
  rw [original,g,passes_add,cancel,reverse_cancel]

theorem run (a : 2≤j) (r : x 0=true)
    (h : At (steps x 28) (n+1315) (train pulse (residual b c) j))
    (d : drop (steps x 28) (n+1315)=strip false) :
    Ascent (Double.config x n) (anchor x n j b c) (delay j b c) (offset j b c) := by
  have e : drop (original x j b c) (n+1315)=tape (entry b c (odd j)) := rear h d
  refine ⟨marked (by rw [original,initialBit,front,r]) e,?_⟩
  intro t z
  rw [Double.translate,move]
  have eq : steps x t=steps (original x j b c) (delay j b c+t) := by
    rw [steps_add,restore a]
  rw [eq,show z-↑(n+407 : Nat)-↑t=z-↑(n+407 : Nat)+↑(delay j b c)-↑(delay j b c+t : Nat) by omega,
    ←move,origin e,shift]
  change Rule30.run (WriteChain.Strip.seed (anchor x n j b c)) (delay j b c+t)
      (z-↑(n+407 : Nat)+↑(delay j b c)+↑(n+1315+(pick j b c).ray+1 : Nat))=_
  congr 1
  unfold offset
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
