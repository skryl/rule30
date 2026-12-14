import Rule30.QuickLibraryPulse
import Rule30.PacketSpatial

/-!
The same physical left tape supplies an instruction stream for
every finite right word. Eventual periodicity of the instructions
implies eventual spatial periodicity of the left tape.
-/
namespace Rule30.Quick.Seven.Library.Pulse
open Watched.Control (Rail pairs)

abbrev Program := Nat → Op

def build (p : Program) (k : Nat) : Nat → Rail
  | 0 => fun _ => false
  | n+1 => (p k).emit (build p (k+1) n)

def tape (p : Program) (k i : Nat) := build p k (i+1) i
def start (p : Program) (w : Nat) := seed (tape p 0) w

def word (p : Program) (w : Nat) : Nat → Nat
  | 0 => w
  | n+1 => (p n).next (word p w n)

def Same (x y : Rail) (n : Nat) := ∀ i<n, x i=y i

variable {p : Program} {n m i : Nat} {x y : Rail}

theorem Same.pull (h : Same x y n) (q : Bool × Bool) :
    Same (Pulse.pull x q) (Pulse.pull y q) n := by
  have same : ∀ i≤n, pairs x q i=pairs y q i := by
    intro i
    induction i with
    | zero => intro; rfl
    | succ i ih => intro l;rw [pairs,pairs,h i (by omega),ih (by omega)]
  intro i hi
  exact congrArg Prod.fst (same _ hi)

theorem Same.wind (h : Same x y n) (o : Op) (r : Nat) :
    Same (o.wind x r) (o.wind y r) n := by
  induction r with
  | zero => exact h
  | succ r ih => rw [Op.wind,Op.wind]; exact ih.pull _

theorem Same.emit (h : Same x y n) (o : Op) :
    Same (o.emit x) (o.emit y) (11+n) := by
  intro j hj
  rw [Op.emit,Op.emit]
  split
  · rfl
  exact h.wind _ _ _ (by omega)

theorem converge (p : Program) (k : Nat) (le : n≤m) :
    Same (build p k n) (build p k m) (11*n) := by
  induction n generalizing k m with
  | zero => intro i hi;omega
  | succ n ih =>
    obtain ⟨a,rfl⟩ : ∃ a, m=a+1 := ⟨m-1,by omega⟩
    rw [build,build,show 11*(n+1)=11+11*n by omega]
    exact (ih _ (by omega)).emit _

theorem agrees (p : Program) (k n : Nat) : Same (build p k n) (tape p k) (11*n) := by
  intro i hi
  have a := converge p k (n:=n) (m:=n+i+1) (by omega) i hi
  have b := converge p k (n:=i+1) (m:=n+i+1) (by omega) i (by omega)
  exact a.trans b.symm

theorem supply (p : Program) (k : Nat) :
    tape p k=(p k).emit (tape p (k+1)) := by
  funext i
  exact (agrees p (k+1) i).emit _ i (by omega)

theorem orbit (p : Program) (w k : Nat) :
    run (start p w) (11*k)=seed (tape p k) (word p w k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,run_add,ih,supply p k,execute,word]

theorem issued (p : Program) (w k : Nat) : Issued (run (start p w) (11*k)) (p k) := by
  rw [orbit,supply p k]
  exact (seed_left _ _).issued

theorem read (p : Program) (w k i : Nat) :
    run (start p w) (11*k) ↑i=(word p w k).testBit i := by
  rw [orbit]
  simpa using (seed_data (tape p k) (word p w k)) i

def Cyclic (p : Program) (i m : Nat) := ∀ k≥i, p (k+m)=p k

theorem Cyclic.tape (h : Cyclic p i m) : Pulse.tape p (i+m)=Pulse.tape p i := by
  have same (n k : Nat) (le : i≤k) : build p (k+m) n=build p k n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih => rw [build,build,h k le,show k+m+1=k+1+m by omega,ih _ (by omega)]
  funext j
  exact congrFun (same _ _ (Nat.le_refl i)) j

open Diagonal.Packets.Spatial

/-- The period is a property of the program alone. -/
theorem Cyclic.exterior (h : Cyclic p i m) (pos : 0<m) :
    ∃ a b : Nat, 0<b ∧ a+b≤11*(i+m)+2^(22*(i+m)) ∧
      ∀ j≥a, Pulse.tape p 0 (j+b)=Pulse.tape p 0 j := by
  let x := start p 0
  have left : ∀ l : Int, l ≤ -↑(11*(i+m):Nat)-1 →
      Diagonal.Packets.Ground.right x (11*(i+m)) l =
      Diagonal.Packets.Ground.right x (11*i) (l+↑(11*m:Nat)) := by
    intro l hl
    unfold Diagonal.Packets.Ground.right x
    rw [orbit,orbit,h.tape,seed,seed,if_pos (by omega),if_pos (by omega),
      show l+↑(11*m:Nat)+↑(11*i:Nat)=l+↑(11*(i+m):Nat) by omega]
  have d := determines (by omega : 0<11*m) (by omega : 11*m+2*(11*i)≤2*(11*(i+m))) left
  obtain ⟨r,b,u,v,f⟩ := d.repeats
  refine ⟨11*(i+m)+r,b,u,by rw [show 22*(i+m)=2*(11*(i+m)) by omega];omega,?_⟩
  intro j hj
  have a := f (-1-↑j) (by omega)
  unfold x start at a
  rw [seed,seed,if_pos (by omega),if_pos (by omega),
    show ((-1:Int)-(-1-↑j-↑b)).toNat=j+b by omega,show ((-1:Int)-(-1-↑j)).toNat=j by omega] at a
  exact a

end Rule30.Quick.Seven.Library.Pulse
