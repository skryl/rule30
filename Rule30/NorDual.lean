import Rule30.NorInfluence

/-!
Two raw addresses sampled together. A previously computed NOR
answer selects which raw cell is toggled. Each updated bit is
the command of a physical NOR gate. Both answers, both original
raw bits and the incoming register may vary independently.
-/
namespace Rule30.NorDual
open Packet Plan.Packed Stride Forward Forward.Cert NorPacket

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

def carry (b z : Bool) := b && !z

namespace Cert
def width (b : Bool) := if b then 624 else 616

def base (d : Op) (b : Bool) :=
  evolve (t37 d 2 false false b) 173

def input (d : Op) (b y z : Bool) := edit (edit (base d b) 606 y) 592 z
def output (d : Op) (b y z : Bool) := evolve (input d b y z) 5

def to210 := [false,false] ++ List.replicate 57 true
def to215 := [false,true,false]
def to312 := [false] ++ List.replicate 33 true ++ [false,false]

theorem times :
    elapsed to210 = 173 ∧ elapsed to215 = 5 ∧ elapsed to312 = 102 := by decide +kernel

theorem init (d : Op) (x a b : Bool) :
    checkSteps (base d b) (width b) (k37 a) (t37 d 2 x a b) to210 = true := by
  decide +revert +kernel

theorem zero (d : Op) (b : Bool) :
    (base d b).testBit 606 = false ∧ (base d b).testBit 592 = false := by
  decide +revert +kernel

theorem two (d : Op) (b y z : Bool) :
    checkSteps (output d b y z) 608 (width b) (input d b y z) to215 = true ∧
    triple (output d b y z) 605 (y ^^ b) ∧
    triple (output d b y z) 591 (!(z ^^ b)) := by
  decide +revert +kernel

theorem out (d : Op) (b y z : Bool) :
    checkSteps (answer d 2 (carry b z)) 460 (width b) (input d b y z) to312 = true := by
  decide +revert +kernel

end Cert

/-- Replace the right and left command independently at time 210. -/
def load (r : Row) (j : Int) (y z : Bool) :=
  put (put r (j-96) y) (j-110) z

def prepared (r : Row) (j : Int) (a b : Bool) :=
  run (at37 r j a b) 173

def loaded (r : Row) (j : Int) (a b y z : Bool) :=
  load (prepared r j a b) j y z

variable {r : Row} {j : Int} {x : Bool} {w : Nat → Op}

theorem pre (h : Ready r j x w) (e : w 0 = 2) (a b : Bool) :
    Has (prepared r j a b) (j-702) (Cert.width b) (Cert.base (w 1) b) := by
  have u := strip37 h a b
  rw [e] at u
  have v := sound u (Cert.init _ _ _ _)
  rw [Cert.times.1,show j-875+↑(173:Nat)=j-702 by omega] at v
  exact v

theorem slots (h : Ready r j x w) (e : w 0 = 2) (a b : Bool) :
    prepared r j a b (j-96) = false ∧ prepared r j a b (j-110) = false := by
  have v := pre h e a b
  have k : 607 ≤ Cert.width b := by cases b <;> decide
  have z := Cert.zero (w 1) b
  rw [v _ (by omega),v _ (by omega),show j-702+↑(606:Nat)=j-96 by omega,
    show j-702+↑(592:Nat)=j-110 by omega] at z
  exact z

theorem fixed (h : Ready r j x w) (e : w 0 = 2) (a b : Bool) :
    loaded r j a b false false = prepared r j a b := by
  funext i
  simp only [loaded,load,put]
  split
  · rename_i eq;rw [eq,(slots h e _ _).2]
  split
  · rename_i eq;rw [eq,(slots h e _ _).1]
  rfl

theorem commands (r : Row) (j : Int) (a b y z : Bool) :
    loaded r j a b y z (j-96) = y ∧ loaded r j a b y z (j-110) = z := by
  simp [loaded,load,put,show j-96≠j-110 by omega]

theorem window (h : Ready r j x w) (e : w 0 = 2) (a b y z : Bool) :
    Has (loaded r j a b y z) (j-702) (Cert.width b) (Cert.input (w 1) b y z) := by
  have u := edited (edited (pre h e a b) 606 y) 592 z
  rw [show j-702+↑(606:Nat)=j-96 by omega,show j-702+↑(592:Nat)=j-110 by omega] at u
  exact u

/-- The two gate windows occur in the very same row. -/
theorem read (h : Ready r j x w) (e : w 0 = 2) (a b y z : Bool) :
    let v := run (loaded r j a b y z) 5
    NorSweep.Gate v (j-91) (y ^^ !b) false ∧
    NorSweep.Gate v (j-105) (z ^^ b) false := by
  have c := Cert.two (w 1) b y z
  have u := sound (window h e a b y z) c.1
  rw [Cert.times.2.1,show j-702+↑(5:Nat)=j-697 by omega] at u
  have r1 := c.2.1
  have r2 := c.2.2
  unfold triple at r1 r2
  rw [u _ (by decide),u _ (by decide),u _ (by decide),
    show j-697+↑(605:Nat)=j-91-1 by omega,show j-697+↑(605+1:Nat)=j-91 by omega,
    show j-697+↑(605+2:Nat)=j-91+1 by omega,
    show (!(y ^^ b))=(y ^^ !b) by cases y <;> cases b <;> decide] at r1
  rw [u _ (by decide),u _ (by decide),u _ (by decide),
    show j-697+↑(591:Nat)=j-105-1 by omega,show j-697+↑(591+1:Nat)=j-105 by omega,
    show j-697+↑(591+2:Nat)=j-105+1 by omega,Bool.not_not] at r2
  exact ⟨⟨r1.1,r1.2.1,r1.2.2⟩,⟨r2.1,r2.2.1,r2.2.2⟩⟩

theorem answers (h : Ready r j x w) (e : w 0 = 2) (a b y z : Bool) :
    let v := run (loaded r j a b y z) 6
    v (j-91) = (y ^^ b) ∧ v (j-105) = !(z ^^ b) := by
  have g := read h e a b y z
  have r1 := g.1.result
  have r2 := g.2.result
  rw [Pulse.cell,show j-91-1+↑(1:Nat)=j-91 by omega,← run_add] at r1
  rw [Pulse.cell,show j-105-1+↑(1:Nat)=j-105 by omega,← run_add] at r2
  simp only [NorSweep.nor,Bool.or_false,
    show (!(y ^^ !b))=(y ^^ b) by cases y <;> cases b <;> decide] at r1 r2
  exact ⟨r1,r2⟩

/-- The next instruction receives b AND NOT z. In particular
z is a literal input of a nonlinear operation on the selector. -/
theorem complete (h : Ready r j x w) (e : w 0 = 2) (a b y z : Bool) :
    Ready (run (loaded r j a b y z) 102) (j-144) (carry b z) (fun k => w (k+1)) := by
  have out := sound (window h e a b y z) (Cert.out _ _ _ _)
  have eq : act 2 (carry b z) = carry b z := by cases b <;> cases z <;> decide
  rw [Cert.times.2.2,show j-702+↑(102:Nat)=j-600 by omega,answer,eq] at out
  have both := Has.split (n:=456) (m:=4) (a:=packet (w 1))
    (b:=state (carry b z)) out
  rw [show j-600+↑(456:Nat)=j-144 by omega] at both
  refine ⟨both.2,?_⟩
  intro k
  cases k with
  | zero =>
    rw [show reader.start (j-144) 0 = j-600 by
      change j-144-(456:Int)*(0+1)=j-600;omega]
    exact both.1
  | succ k =>
    intro i hi
    rw [(NorPacket.complete h a b).tape (k+1) i hi,show (275:Nat)=173+102 by decide,run_add]
    apply light_cone
    intro m _ upper
    change i < 456 at hi
    change m ≤ j-144-(456:Int)*(↑(k+1:Nat)+1)+↑i+↑(102:Nat) at upper
    rw [loaded,load,put,if_neg (by omega),put,if_neg (by omega)]
    rfl

end Rule30.NorDual
