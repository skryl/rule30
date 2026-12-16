import Rule30.ForwardLoomBraidBell110LadderCone

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Ladder
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

def literal (v : Nat) : Row := fun i => v.testBit i.toNat
def step (v : Nat) := Link.reset (Link.upper v)
def arg (v : Nat) : Nat → Nat
  | 0 => v
  | k+1 => step (arg v k)
def aperture (v k : Nat) := Link.upper (arg v k)
def test (v k : Nat) := Link.test (aperture v k)
def pass (v : Nat) : Nat → Bool
  | 0 => true
  | k+1 => pass v k && !test v k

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

theorem probeExact (s : Silent (board (literal v)) k) :
    probe (board (literal v)) k=test v k := by
  have a := arrive s 5
  have e (i : Nat) (l : i<5) : (aperture v k).testBit i=
      face (run (board (literal v)) (period*k)) i := by simpa using a i l
  rw [probe,read,test,Link.test,e 2 (by decide),e 3 (by decide),e 4 (by decide)]
  rfl

theorem passed (v k : Nat) : pass v k=true ↔ Silent (board (literal v)) k := by
  induction k with
  | zero => simp [pass,Silent]
  | succ k ih =>
    rw [pass,Bool.and_eq_true,Bool.not_eq_true',ih]
    constructor
    · rintro ⟨p,h⟩ j l
      by_cases q : j=k
      · subst j;exact (probeExact p).trans h
      exact p _ (by omega)
    intro g
    have p : Silent (board (literal v)) k := fun j u => g j (by omega)
    exact ⟨p,(probeExact p).symm.trans (g k (by omega))⟩

theorem hit (p : pass v k=true) (g : test v k=true) : Fires (board (literal v)) k := by
  have s := (passed v k).mp p
  exact ⟨s,(probeExact s).trans g⟩

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Ladder
