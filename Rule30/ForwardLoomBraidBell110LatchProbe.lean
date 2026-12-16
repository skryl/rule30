import Rule30.ForwardLoomBraidBell110LatchCone

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Latch
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)
def literal (v : Nat) : Row := fun i => v.testBit i.toNat
def step (v : Nat) := reset (Link.upper v)
def arg (v : Nat) : Nat → Nat
  | 0 => v
  | k+1 => step (arg v k)
def aperture (v k : Nat) := Link.upper (arg v k)
variable {k v m : Nat}

theorem data (v k : Nat) (s : Silent (board (literal v)) k) (m : Nat) :
    Has (run (board (literal v)) (period*k)) 0 m (arg v k) := by
  induction k generalizing m with
  | zero =>
    rw [Nat.mul_zero,run,arg]
    intro i _
    rw [board,if_neg (by omega),if_neg (by omega),literal,Int.zero_add]
    simp
  | succ k ih =>
    have p : Silent (board (literal v)) k := fun j u => s j (by omega)
    have r := (initial (literal v)).waiting p
    rw [Nat.mul_succ,run_add,arg,step]
    exact returned r (upper r (ih p _))

theorem arrive (s : Silent (board (literal v)) k) (m : Nat) :
    Has (face (run (board (literal v)) (period*k))) 0 m (aperture v k) :=
  upper ((initial _).waiting s) (data v k s _)

theorem observe (s : Silent (board (literal v)) k) (m : Nat) :
    Has (run (board (literal v)) (period*k+10055)) 8 m (aperture v k>>>2) := by
  intro i l
  have g := arrive s (2+m) (2+i) (by omega)
  rw [face,view,←run_add,show (6:Int)+(0+↑(2+i:Nat))=8+↑i by omega] at g
  rw [Nat.testBit_shiftRight]
  exact g

theorem sampleExact {u : Nat} (b : u<64) (s : Silent (board (literal v)) k)
    (g : agree 6 (aperture v k>>>2) u=true) :
    Has (run (board (literal v)) (period*k+10055)) 8 6 u ∧ probe (board (literal v)) k=code u := by
  have a := (observe s 6).replace (m:=6) (b:=u) (by decide) g
  refine ⟨a,?_⟩
  rw [probe,answer]
  apply congrArg code
  apply observed _ b
  intro i l
  rw [face,view,←run_add,show (6:Int)+(2+↑i)=8+↑i by omega]
  exact a i l

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Latch
