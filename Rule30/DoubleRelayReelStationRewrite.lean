import Rule30.DoubleRelayReelStationJointRun

/-! With every control bit high the joint port emits a complete
cyclic tag queue on three fixed physical cells. Every pass rewrites
the queue. Read from the west through the first one. -/
namespace Rule30.DoubleRelay.Reel.Station.Rewrite
open HiddenTile HiddenTile.Holly.Home
open Ivy.Bud (Stored)
open Rule30.Packet (Has evolve)
open Plan.Packed (join)
open Siren (busy controls spinSafe tail)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

inductive Form where
  | one
  | two
  | three
deriving DecidableEq

def Form.pair : Form → Nand.Pair
  | .one => high
  | .two => idle
  | .three => (false,true)

def Form.word : Form → List Bool
  | .one => [true]
  | .two => [false,true]
  | .three => [false,false,true]

def Form.next : Form → Form
  | .one => .three
  | .two => .one
  | .three => .two

def Form.byte : Form → Nat
  | .one => 3
  | .two => 6
  | .three => 4

def Form.width : Form → Nat
  | .one => 24
  | .two => 18
  | .three => 23

def Form.data : Form → Nat
  | .one => 10158192
  | .two => 119136
  | .three => 91840

def Form.strip (s : Form) := evolve (join 1 19 327684 s.data) 1
def Form.size (s : Form) := 17+s.width
def Form.ready (s : Form) (x : Row) (i : Nat) := Live x busy i s.pair true
def Form.seed (s : Form) (r : Row) := Station.seed busy s.pair true r

def decode (x : Row) :=
  if x (-69) then [true] else if x (-68) then [false,true] else [false,false,x (-67)]

def program : CTS.Program := ⟨1,by decide,fun _ => [false,false,true]⟩
def Form.config (s : Form) := CTS.initial program s.word

def Form.atStep (s : Form) : Nat → Form
  | 0 => s
  | n+1 => (s.atStep n).next

def clock (k : Nat) := period*k+154

variable {x y : Row} {s : Form} {h : Bool} {i : Nat}

theorem next (s : Form) : CTS.next s.config=s.next.config := by cases s <;> rfl

theorem source (s : Form) (n : Nat) :
    iterateSource CTS.next s.config n=(s.atStep n).config := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have e (s : Form) (k : Nat) : s.next.atStep k=s.atStep (k+1) := by
      induction k with
      | zero => rfl
      | succ k hk => rw [Form.atStep,hk];rfl
    rw [iterateSource,next,ih,e]

theorem initial (s : Form) (r : Row) : s.ready (s.seed r) 0 := Station.start _ _ _ _

theorem advance (g : s.ready x i) : s.next.ready (run x period) (i+1) := by
  cases s <;> exact Live.next g

theorem visits (g : s.ready x i) (k : Nat) :
    (s.atStep k).ready (run x (period*k)) (i+k) := by
  induction k with
  | zero => simpa using g
  | succ k ih => rw [Nat.mul_succ,run_add];exact advance ih

private def spins := List.replicate 10 327684
private def paths : Form → Two.Feedback.Control.Dense.Steps
  | .one => []
  | .two =>
    [(11,"13333"),(11,"13333"),(12,"13333"),(12,"13333"),(11,"13333"),
     (12,"31333"),(13,"33133"),(13,"13333"),(16,"13333"),(18,"33331")]
  | .three =>
    [(12,"31333"),(11,"13333"),(12,"31333"),(13,"33133"),(13,"13333"),
     (16,"13333"),(18,"33331"),(20,"31333"),(22,"13333"),(23,"13333")]

private theorem checked (s : Form) (u : s≠.one) :
    Ivy.Bud.check s.width s.data spins (paths s) (Holly.width (phase s.pair))
      (Holly.data (phase s.pair))=true := by
  cases s
  · contradiction
  · decide +kernel
  decide +kernel

theorem common (g : Prepared x y s.pair true h) :
    Stored (Fir.view (run x 153) (-72)) (Joint.supply (landing h y)) s.width s.data := by
  by_cases l : s=.one
  · subst s;exact Joint.common (b:=true) g
  have safe : spins.all Holly.guard=true := by simp [spins,spinSafe]
  have w := Holly.route (y:=Joint.supply (landing h y)) safe g.send (checked s l)
  have e : Recurrent.frame (CyclicScan.Twin.after x 23 (-12)) spins.length=
      Fir.view (run x 153) (-72) := by
    funext j
    rw [Recurrent.frame,CyclicScan.Twin.after,show ForwardLoom.Braid.view=Fir.view by rfl,
      Fir.view_run,←run_add,Fir.view,Fir.view,show spins.length=10 by rfl]
    congr 1
    omega
  rwa [e] at w

theorem raw (g : Prepared x y s.pair true h) : Has (run x 154) (-90) s.size s.strip := by
  have a := common g
  have w : Has (Fir.view (run x 153) (-72)) (-19) 19 327684 :=
    (Routing.Op.readied (Holly.shielded spinSafe)
      (y:=Holly.batch (controls 7) (tail (landing h y))) a.base).1
  have d := (w.append a.word).after (m:=s.size) 1 (by unfold Form.size;omega)
  rw [Fir.view_run,←run_add] at d
  intro j l
  rw [Form.strip,d j l,Fir.view]
  congr 1
  omega

theorem cells (g : Prepared x y s.pair true h) :
    Has (run x 154) (-69) 3 s.byte := by
  have d := raw g
  have l : 24≤s.size := by cases s <;> decide
  have m : ∀j : Fin 3,s.byte.testBit j.val=s.strip.testBit (21+j.val) :=
    by cases s <;> decide +kernel
  intro j u
  rw [show s.byte.testBit j=s.strip.testBit (21+j) from m ⟨j,u⟩,d _ (by omega)]
  congr 1
  omega

theorem queue (g : Prepared x y s.pair true h) : decode (run x 154)=s.word := by
  have d := cells g
  have a : run x 154 (-69)=s.byte.testBit 0 := (d 0 (by decide)).symm
  have b : run x 154 (-68)=s.byte.testBit 1 := (d 1 (by decide)).symm
  have c : run x 154 (-67)=s.byte.testBit 2 := (d 2 (by decide)).symm
  rw [decode,a,b,c]
  cases s <;> rfl

theorem literal (g : s.ready x i) (k : Nat) :
    decode (run x (clock k))=(iterateSource CTS.next s.config k).tape := by
  rw [clock,run_add,source]
  exact queue (s:=s.atStep k) (Live.ready (visits g k))

end Rule30.DoubleRelay.Reel.Station.Rewrite
