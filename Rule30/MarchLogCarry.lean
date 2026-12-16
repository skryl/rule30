import Rule30.MarchLogCut

namespace Rule30.MovingReel.March.Log
open Drive (Command)
open Echo (Agree cell route)
open Sand (Difference)
open ForwardLoom.Braid (view)
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
set_option Elab.async false

variable {x y p q : Row} {a b d : Bool} {m n i j k t : Nat}

/-! A right-moving scan transmits a first western difference
without changing its index on the rail. -/
open Watched.Control (Rail pairs push)
open Watched.Control.Motion.Vault.Ray (wire slide)
open Echo (Close)

def Mark (u v : Rail) (k : Nat) := Close u v k ∧ u k≠v k

variable {u v : Rail}

theorem Mark.sliding (s : Mark u v k) (x : Nat) : Mark (slide u x) (slide v x) k := by
  refine ⟨Echo.slideClose s.1 x,?_⟩
  have g (i : Nat) (l : i≤k) :
      pairs u (x.testBit 0,x.testBit 1) i=pairs v (x.testBit 0,x.testBit 1) i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pairs,pairs,ih (by omega),s.1 _ (by omega)]
  rw [slide,slide,pairs,pairs,g _ (by omega),push,push]
  exact fun h=>s.2 ((by decide : ∀a b c d,localRule a c d=localRule b c d → a=b) _ _ _ _ h)

theorem Mark.carry (s : Mark u v k) (x t : Nat) : Mark (wire x t u) (wire x t v) k := by
  induction t generalizing u v with
  | zero => exact s
  | succ t ih => rw [wire,wire];exact ih (s.sliding _)

theorem Mark.wrap (s : Mark u v k) :
    Split (fun j=>u (-1-j).toNat) (fun j=>v (-1-j).toNat) k := by
  constructor
  · intro j l g
    exact s.1 (-1-j).toNat (by omega)
  show u (-1-(-1-(k:Int))).toNat≠v (-1-(-1-(k:Int))).toNat
  rw [show (-1-(-1-(k:Int))).toNat=k by omega]
  exact s.2

theorem Split.duo (s : Split p q k) : Split (Duo.scan p) (Duo.scan q) (k+8) := by
  have e : Mark (Duo.pad p) (Duo.pad q) (k+8) := by
    constructor
    · intro i l
      rw [Duo.pad,Duo.pad]
      split
      · rfl
      exact s.1 _ (by omega) (by omega)
    rw [Duo.pad,Duo.pad,if_neg (by omega),if_neg (by omega),
      show (7:Int)-↑(k+8:Nat)= -1-k by omega]
    exact s.2
  exact (e.carry _ _).wrap

theorem Split.toggle (s : Split p q k) :
    Split (Toggle.load p) (Toggle.load q) (k+186) := by
  have a : Split (Toggle.head p false) (Toggle.head q false) (k+195) :=
    s.many (Toggle.orders false)
  have e : Mark (Toggle.pad p) (Toggle.pad q) (k+186) := by
    constructor
    · intro i l
      rw [Toggle.pad,Toggle.pad];exact a.1 _ (by omega) (by omega)
    rw [Toggle.pad,Toggle.pad,show (-10:Int)-↑(k+186:Nat)= -1-↑(k+195:Nat) by omega]
    exact a.2
  exact (e.carry _ _).wrap

theorem Split.step (s : Split p q k) (g : Fifo.Gate) :
    Split (Toggle.install ⟨g,0⟩ p) (Toggle.install ⟨g,0⟩ q) (k+1091) := by
  have h := (s.toggle.many Toggle.stage).many (Duo.gate fun x _=>x)
  exact (((h.many Duo.take).duo.many Duo.put).many (Duo.gate g))

end Rule30.MovingReel.March.Log
