import Rule30.CouplerStripeSelectGateRestore

/-! The receiver holds the chosen pattern eight ticks before the nominal write. At the write, the rest of the tape is ready for the last four ticks. -/
namespace Rule30.WriteChain.Select.Gate
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Switch.Register (right advance Shared)
open Return (Lower Dock)

def landing (y : Row) (i : Int) (f : Table) :=
  prior (four y i f) (literal i (pattern f)) i (i+↑(16:Nat)) 8

def build (y : Row) (i : Int) (f : Table) (n : Nat) :=
  Code.rewind (landing y i f) (i+16) (delay n-8)

theorem above (y : Row) (i : Int) (f : Table) :
    Shared i (landing y i f) (literal i (pattern f)) :=
  high (j:=i) (blank i (short f)) (by omega) _ _

theorem spare (y : Row) (i : Int) (f : Table) : Shared (i+16) (landing y i f) blanks := by
  intro k u
  rw [above _ i _ _ (by omega)]
  exact blank i (short f) k u

theorem restored (y : Row) (i : Int) (f : Table) (n : Nat) :
    right (build y i f n) (delay n-8)=landing y i f :=
  Code.restore (spare y i f) _

variable {x y : Row} {i : Int} {n : Nat} {f : Table} {c : Bool}

theorem ready (h : Dock x (build y i f n) (port i n) c) (l : 0≤i) :
    Match (right x (delay n-8)) i (pattern f) 16 := by
  have e := large n
  intro k u
  rw [Code.cone h.lower _ _ (by omega) (by unfold port;omega),restored,
    above _ i _ _ (by omega),cells i _ 16 k u]

theorem future (h : Dock x (build y i f n) (port i n) c) :
    Lower (right x (delay n)) (four y i f) i := by
  have e := large n
  intro k l u
  rw [Code.cone h.lower _ _ l (by unfold port;omega)]
  have g := Switch.Register.add (build y i f n) (delay n-8) 8
  rw [show delay n-8+8=delay n by omega,restored] at g
  rw [g]
  exact low (j:=i) (blank i (short f)) (by omega) (four y i f) 8 k l u

theorem idle (h : Dock x (build y i f n) (port i n) c) (l : 0≤i)
    (t : Nat) (k : Int) (u : i+16≤k) (d : k+2*↑t<port i n) :
    right x t k=false := by
  rw [Code.cone h.lower _ _ (by omega) d]
  have m : Shared (i+16) (build y i f n) blanks := Code.still (spare y i f) _
  rw [m.after _ k u,fixed]
  rfl

end Rule30.WriteChain.Select.Gate
