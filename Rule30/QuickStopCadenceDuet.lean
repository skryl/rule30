import Rule30.QuickStopCadenceDuplexResult

/-! One command on every beat. The four initial inputs occupy sixteen valid moving states on the table (0, 01). -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Duet

open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open Watched.Control.Motion.Vault.Ray (walk)
open Duplex (shifted)

abbrev Phase := Fin 2
abbrev Word := List Bool
def table : CTS.Program := ⟨2,by decide,fun i => if i.val=0 then [false] else [false,true]⟩
abbrev Cfg := CTS.Config table
def start (a b : Bool) := CTS.initial table [a,b]
def singleton (b : Bool) : Cfg := ⟨(1:Phase),[b]⟩

def read (x : Row) (s : Int) := (x s).toNat +
  2*(x (s+1)).toNat+4*(x (s+2)).toNat+8*(x (s+3)).toNat+16*(x (s+4)).toNat
def packed (z : Nat) := (z.testBit 0).toNat+2*(z.testBit 1).toNat+4*(z.testBit 2).toNat+
  8*(z.testBit 3).toNat+16*(z.testBit 4).toNat

def phase : Nat → Phase
  | 22 | 20 | 2 | 3 | 0 | 4 | 7 => 1
  | _ => 0
def count : Nat → Nat
  | 8 | 31 | 7 => 0
  | 9 | 11 | 25 | 27 | 3 | 0 | 4 => 2
  | 29 => 3
  | _ => 1
def head (k : Nat) := match count k with
  | 2 => if phase k=0 then k.testBit 4 else !(k.testBit 0 || k.testBit 2)
  | 3 => !k.testBit 0
  | _ => !k.testBit 1
def rear (k : Nat) := if phase k=0 then k.testBit 1 else k.testBit 2
def tape (k : Nat) : Word := match count k with
  | 0 => []
  | 1 => [head k]
  | 2 => [head k,rear k]
  | _ => [head k,rear k,k.testBit 2]

def decode (k : Nat) : Cfg := ⟨phase k,tape k⟩
def append (k : Nat) := if head k then table.rules (phase k) else []

theorem read_top {x : Row} {s : Int} {z : Nat} (h : Top x s z) :
    read x s=packed z := by
  unfold read packed
  rw [←h 0,←h 1,←h 2,←h 3,←h 4]
  simp

abbrev Node := Fin 16
def tag (i : Node) := [41,54,40,43,52,57,35,62,39,59,32,61,36,56,34,63][i.val]?.getD 0
def follow (i : Node) : Node :=
  if i.val=4 then 3 else ⟨(i.val+1)%16,by omega⟩
def visible (i : Node) := packed (tag i)
def cfg (i : Node) := decode (visible i)
def Matches (c d : Cfg) := c.phase=d.phase ∧ c.tape=d.tape
instance (c d : Cfg) : Decidable (Matches c d) := by unfold Matches;infer_instance

theorem eq_cfg {c d : Cfg} (m : Matches c d) : c=d := by
  cases c;cases d;simp only [Matches] at m;simp [m.1,m.2]

set_option maxHeartbeats 3000000 in
theorem transitions : ∀ i : Node,(cfg i).tape≠[] →
    walk (tag i) 11=tag (follow i) ∧
    Matches (CTS.next (cfg i)) (cfg (follow i)) ∧
    (cfg i).tape=head (visible i)::(cfg i).tape.tail ∧
    (cfg (follow i)).tape=(cfg i).tape.tail++append (visible i) := by decide +kernel

def Rel (x : Row) (s : Int) (c : Cfg) := ∃ i : Node, Top x s (tag i) ∧ c=cfg i

variable {x : Row} {s : Int} {c : Cfg} {n : Nat}

theorem Rel.readout (r : Rel x s c) : decode (read x s)=c := by
  obtain ⟨i,h,rfl⟩ := r
  rw [read_top h];rfl

theorem Rel.step (r : Rel x s c) (h : ¬CTS.halted c) :
    c.tape=head (read x s)::c.tape.tail ∧
    (CTS.next c).tape=c.tape.tail++append (read x s) ∧
    Rel (run x 11) (s+11) (CTS.next c) := by
  obtain ⟨i,v,rfl⟩ := r
  obtain ⟨f,b,y,z⟩ := transitions i h
  rw [read_top v,eq_cfg b]
  refine ⟨y,z,follow i,?_,rfl⟩
  have q := shifted v 11
  rw [f] at q
  exact q

def before (c : Cfg) (n : Nat) := ∀j<n, ¬CTS.halted (iterateSource CTS.next c j)

theorem advance (c : Cfg) (k : Nat) :
    iterateSource CTS.next c (k+1)=CTS.next (iterateSource CTS.next c k) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih (CTS.next c)

theorem Rel.visit (r : Rel x s c) (h : before c n) :
    Rel (run x (11*n)) (s+↑(11*n:Nat)) (iterateSource CTS.next c n) := by
  induction n with
  | zero => simpa [iterateSource,run] using r
  | succ n ih =>
    have g := ((ih (fun i e => h _ (by omega))).step (h n (by omega))).2.2
    rw [Nat.mul_succ,advance,run_add,Int.natCast_add,←Int.add_assoc]
    exact g

end Rule30.Quick.Stop.Free.Port.Cadence.Duet
