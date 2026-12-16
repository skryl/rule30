import Rule30.TagRelayApexTagCut
import Rule30.TagRelayApexTagPrint
import Rule30.TagRelayApexStream
import Rule30.HiddenTileIvyTape

/-! A stationary register for the cyclic tag program ε, ε, 011.
The western commands repeat in groups of three independently of the
initial word. Their shared dictionary also serves the intermediate phases. -/
namespace Rule30.TagRelay.Apex.Tag
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready placed)
open Ivy.Fifo (Word takeOne line)

def bits (s : String) : Word := s.toList.map (· == '1')
def source : CTS.Program := ⟨3,by decide,fun j => if j.val=2 then bits "011" else []⟩
def tape (i : Nibble) :=
  bits (["0011011","01","111","011","011011","","1011","0111",
    "1","11","1011011","1111","0011","0","01011","11011"][i.val]!)
def reaches (i : Nibble) (n : Nat) := line source (tape i) n

def spins : Nat := 8
def visit : Nat := 17380
def step (k : Nat) : Finish := if k%3=2 then Print.finish else Cut.finish
def program : Stream.Program := fun k => (step k).command spins
def row (i : Nibble) := Stream.input program i
def position (i : Nibble) (n : Nat) := Stream.state program i n
def move (k : Nat) (i : Nibble) := (program k).state i

/-- Legal register contents for each of the three cursors. -/
def allowed (k : Nat) (i : Nibble) : Bool :=
  if k%3=0 then true else if k%3=1 then [2,3,4,5,6,8,9,15].contains i else
    [3,5,6,8,9,15].contains i

theorem same (k : Nat) : step (k+3)=step k := by
  unfold step
  rw [Nat.add_mod_right]

theorem unique (i j : Nibble) : tape i=tape j ↔ i=j := by decide +revert +kernel

theorem allowedStep (k : Nat) (i : Nibble) (g : allowed k i=true) :
    allowed (k+1) (move k i)=true ∧
      tape (move k i)=takeOne (Ivy.Fifo.table source k) (tape i) := by
  have tab : ∀r : Fin 3,∀v : Nibble,allowed r.val v=true →
      allowed (r.val+1) (move r.val v)=true ∧
        tape (move r.val v)=takeOne (Ivy.Fifo.table source r.val) (tape v) := by decide +kernel
  have e : allowed (k%3)=allowed k := by unfold allowed; rw [Nat.mod_mod]
  have m : move (k%3)=move k := by unfold move program step; rw [Nat.mod_mod]
  have c : Ivy.Fifo.cursor source (k%3)=Ivy.Fifo.cursor source k := Fin.ext (Nat.mod_mod _ _)
  have a : allowed (k%3+1)=allowed (k+1) := by
    unfold allowed
    rw [show (k%3+1)%3=(k+1)%3 by omega]
  have h := tab ⟨k%3,by omega⟩ i
  dsimp only at h
  rw [e,m,a,Ivy.Fifo.table,c] at h
  exact h g

theorem next (i : Nibble) (n : Nat) : position i (n+1)=move n (position i n) := rfl

theorem correct (i : Nibble) (n : Nat) :
    allowed n (position i n)=true ∧ tape (position i n)=reaches i n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [next]
    have h := allowedStep n _ ih.1
    refine ⟨h.1,?_⟩
    rw [h.2,ih.2,reaches,reaches,Ivy.Fifo.tick]

theorem empty (i : Nibble) (n : Nat) : position i n=5 ↔ reaches i n=[] := by
  rw [←(correct i n).2]
  exact (unique _ 5).symm

theorem clock (n : Nat) : Stream.clock program n=visit*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Stream.clock,ih,Nat.mul_succ];rfl

def Prepared (x : Row) (i : Nibble) := Ready x (Stream.tape program 0) i

theorem loaded (i : Nibble) : Prepared (row i) i := placed _ _

theorem ready {x : Row} {i : Nibble} (g : Prepared x i) (n : Nat) :
    Ready (run x (visit*n)) ((step n).issue spins (Stream.tape program (n+1))) (position i n) := by
  rw [←clock]
  exact ⟨(Stream.resume g n).base.trans (Stream.installed program n),(Stream.resume g n).word⟩

theorem execute {x : Row} {i : Nibble} (g : Prepared x i) (n : Nat) :
    ∃j, Ready (run x (visit*n)) (Stream.tape program n) j ∧ tape j=reaches i n := by
  rw [←clock]
  exact ⟨_,Stream.resume g n,(correct i n).2⟩

end Rule30.TagRelay.Apex.Tag
