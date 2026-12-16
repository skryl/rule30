import Rule30.DrumPitchLogicSupply

/-! The initial western strip depends only on the program. At each
receipt the computed output is already in the next pair of input
cells. The only use of patch is at initialization. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic
open DrumMirror.Rail (Held code Tape)
open Penta
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

abbrev Program := Nat → Update

def state (p : Program) (u : Data) : Nat → Data
  | 0 => u
  | j+1 => p j (state p u j)

def script (p : Program) (R : Nat) : Supply.Script := fun j => slot R (p j)
def tape (p : Program) (R : Nat) := Supply.tape (script p R)
def west (p : Program) (R : Nat) := Supply.west (script p R)
def base (p : Program) (R : Nat) := Supply.base (script p R)

def raw (p : Program) (R : Nat) (tail : Row) : Row := fun i =>
  if i<5 then film (base p R) i else tail i

def row (p : Program) (R : Nat) (u : Data) (tail : Row) := patch (raw p R tail) u

def Stored (p : Program) (R j : Nat) (x : Row) (u : Data) :=
  ∀m, Held x (tape p R j m) 20 (entry u)

def Fresh (p : Program) (R j : Nat) (x : Row) (u : Data) :=
  ∀m, Ready x (tape p R (j+1) m) R (p j) u

variable {R j : Nat} {p : Program} {x : Row} {u : Data}

theorem positive (p : Program) (h : 2≤R) (j : Nat) : 0<(script p R j).length := by
  rw [script,slotLength h]; omega

theorem prepared (p : Program) (h : 2≤R) : Stored p R 0 (base p R) 0 :=
  Supply.prepared _ (positive p h)

theorem Stored.enter (a : Stored p R j x u) :
    Fresh p R j (film x) u ∧ film x 4=status u :=
  ⟨fun m => (Logic.enter (f:=p j) (a (m+1))).1,(Logic.enter (f:=p j) (a 1)).2⟩

theorem Stored.left (a : Stored p R j x u) (h : 2≤R) (i : Int) (hi : i<0) :
    x i=west p R j i :=
  (a (-i).toNat).tape i (by have z := Supply.enough _ (positive p h) j (-i).toNat; unfold tape; omega) hi

theorem boot (p : Program) (h : 2≤R) (u : Data) (tail : Row) :
    Fresh p R 0 (row p R u tail) u := by
  intro m
  obtain ⟨a,b⟩ := (prepared p h).enter
  have w : ∀i,i<5 → raw p R tail i=film (base p R) i := by
    intro i l; rw [raw,if_pos l]
  exact (Door.free (a m) b w).write u

theorem changedSites (p : Program) (R : Nat) (u v : Data) (tail : Row) (i : Int) :
    row p R u tail i≠row p R v tail i ↔
      (i= -1 ∧ front u≠front v) ∨ (i=2 ∧ rear u≠rear v) := by
  by_cases a : i= -1
  · subst i; simp [row,patch,EdgeTrain.put]
  by_cases b : i=2
  · subst i; simp [row,patch,EdgeTrain.put]
  simp [row,patch,EdgeTrain.put,a,b]

theorem exterior (p : Program) (R : Nat) (u : Data) (tail : Row) (i : Int) (l : 5≤i) :
    row p R u tail i=tail i := by
  rw [row,patch,EdgeTrain.put,if_neg (by omega),EdgeTrain.put,if_neg (by omega),raw,if_neg (by omega)]

theorem Fresh.store (a : Fresh p R j x u) (h : 2≤R) :
    Stored p R (j+1) (stepBy (release x) (20*R-1)) (p j u) :=
  fun m => (runSlot h (a m)).1

theorem Fresh.next (a : Fresh p R j x u) (h : 2≤R) :
    Fresh p R (j+1) (Tern.frame x (20*R)) (p j u) ∧
    Tern.frame x (20*R) 4=status (p j u) := by
  have z := (a.store h).enter
  rw [aligned,show 1+(20*R-1)=20*R by omega] at z
  exact z

theorem epoch (p : Program) (h : 2≤R) (u : Data) (tail : Row) (j : Nat) :
    Fresh p R j (Tern.frame (row p R u tail) (20*R*j)) (state p u j) := by
  induction j with
  | zero => rw [Nat.mul_zero,zero]; exact boot p h u tail
  | succ j ih => rw [Nat.mul_succ,compose,state]; exact (ih.next h).1

theorem observe (p : Program) (h : 2≤R) (u : Data) (tail : Row) (j : Nat) :
    let y := Tern.frame (row p R u tail) (20*R*j)
    let v := state p u j
    y (-1)=front v ∧ y 2=rear v ∧ Signals y R v ∧
      Tern.frame y (20*R) 4=status (p j v) := by
  have a := epoch p h u tail j
  have b := Door.pins (a 0)
  exact ⟨b.1,b.2,(runSlot h (a 0)).2,(a.next h).2⟩

/-- The next input is computed from the current two cells on this same orbit. -/
theorem writeback (p : Program) (h : 2≤R) (u : Data) (tail : Row) (j : Nat) :
    let x := row p R u tail
    let y := Tern.frame x (20*R*j)
    let z := Tern.frame x (20*R*(j+1))
    let v := p j (mk (y (-1)) (y 2))
    z (-1)=front v ∧ z 2=rear v ∧ z 4=status v := by
  dsimp only
  have a := epoch p h u tail j
  have b := Door.pins (a 0)
  have c := a.next h
  have d := Door.pins (c.1 0)
  rw [Nat.mul_succ,compose,b.1,b.2,(by decide : ∀i, mk (front i) (rear i)=i) (state p u j)]
  exact ⟨d.1,d.2,c.2⟩

def nandWrite : Update := fun v => mk (status v) (rear v)

theorem nand (h : 2≤R) (u : Data) (tail : Row) (j : Nat) :
    let x := row (fun _ => nandWrite) R u tail
    let y := Tern.frame x (20*R*j)
    let z := Tern.frame x (20*R*(j+1))
    z (-1)=(!(y (-1) && y 2)) ∧ z 2=y 2 ∧ (0<j → z (-1)=y 4) := by
  have a := writeback (fun _ => nandWrite) h u tail j
  dsimp only at a ⊢
  have b : ∀r s, front (nandWrite (mk r s))=(!(r && s)) ∧
      rear (nandWrite (mk r s))=s := by decide
  refine ⟨a.1.trans (b _ _).1,a.2.1.trans (b _ _).2,?_⟩
  intro pos
  rw [a.1,(b _ _).1]
  cases j with
  | zero => omega
  | succ j =>
    have c := (epoch (fun _ => nandWrite) h u tail j).next h
    have d := Door.pins (c.1 0)
    rw [Nat.mul_succ,compose,d.1,d.2,c.2]
    rfl

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic
