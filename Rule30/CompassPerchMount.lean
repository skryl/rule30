import Rule30.CompassPerchRead

/-!
The program header is the ordinary Queue header. The input has a
literal archive under tap zero and a launch on the calibrated
board. Starting at a sufficiently high address puts all visits
inside the uniform read region, without bounding the run.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Perch

open Pulse (Word)
open Queue (Splice panel)
open Queue.Tower (Tail witness)
open CTS (Program)

def top (p : Program) := (panel p).tap 0
def base (p : Program) (w : Word) := top p-↑w.length-1
def raw (p : Program) (w : Word) : Row := fun i =>
  if i≤base p w then wall (base p w) i
  else if i<top p then (w[(i-base p w-1).toNat]?).getD false
  else (panel p).stream 0 i

theorem tail (p : Program) (w : Word) : Tail (raw p w) (base p w) := by
  intro i
  rw [raw,if_pos (by omega),atOffset]

theorem archive (p : Program) (w : Word) (i : Nat) (h : i<w.length) :
    raw p w (base p w+1+↑i)=w[i] := by
  have g : base p w+1+↑i<top p := by unfold base;omega
  rw [raw,if_neg (by omega),if_pos g,show (base p w+1+↑i-base p w-1).toNat=i by omega,
    List.getElem?_eq_getElem h]
  rfl

def board (p : Program) (w : Word) : Splice where
  u := raw p w
  q := panel p
  E := 0
  k := 0
  h := by
    intro i h
    change top p≤i at h
    rw [raw,if_neg (by unfold base;omega),if_neg (by omega)]
  B j := witness (base p w) (top p) ((panel p).P*2^j)
  L j := by
    rw [Queue.Tower.double]
    exact (tail p w).changed _ _

theorem enabled (p : Program) (w : Word) : (board p w).Enabled p := ⟨rfl,rfl⟩

def offset (p : Program) (w : Word) := p.size*(w.length+220)
def index (p : Program) (w : Word) (n : Nat) := 3*(offset p w+n)
def ready (p : Program) (w : Word) := (board p w).deck (index p w 0) w

theorem phase (p : Program) (w : Word) (n : Nat) :
    (Queue.phase p (index p w n)).val=n%p.size := by
  simp only [Queue.phase,index,offset,show ∀ n : Nat, 3*n/3=n by intro n;omega,
    Nat.mul_add_mod_self_left]

theorem initial (p : Program) (w : Word) :
    (board p w).State (CTS.initial p w) (ready p w) := by
  refine ⟨index p w 0,?_,rfl⟩
  apply Fin.ext
  rw [phase]
  rfl

theorem deep (s : Splice) (j : Nat) : s.tap j+↑j≤s.tap 0 := by
  induction j with
  | zero => simp
  | succ j ih => have := s.decrease j;omega

theorem covered (p : Program) (w : Word) (n : Nat) :
    beam (board p w) (index p w n)+631≤base p w := by
  have g := deep (board p w) (index p w n+1)
  rw [(board p w).early 0 (Nat.zero_le _)] at g
  change _≤top p at g
  have h : w.length+220≤offset p w := Nat.le_mul_of_pos_left _ p.positive
  unfold beam index base top at *
  omega

end Rule30.Rotor.Front.Pair.Compass.Perch
