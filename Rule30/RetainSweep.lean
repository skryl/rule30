import Rule30.RetainClock

/-!
One packed Rule 30 trajectory for the eight possible register states.
The width bound only assumes a segment of the periodic driver.
-/
namespace Rule30.Rotor.Retain.Orbit
open Ruler Plan.Packed

private def col (i : Nat) := if i<3 then i else 3+(i-3)%19
private def wide (r : Nat) := join 8 22 r (r >>> 24)
private def advance (r : Nat) := update 8 (wide r) &&& ones 176

def execute (r : Nat) : Nat → Nat
  | 0 => r
  | t+1 => execute (advance r) t

def initial := 0xffffff00ff000000ff00ffff0000fffffffffff0ccaa

def extract (r k : Nat) : Triple := ⟨bit 8 r 2 k,bit 8 r 1 k,bit 8 r 0 k⟩

theorem execute_add (r t u : Nat) : execute (execute r t) u=execute r (t+u) := by
  induction t generalizing r with
  | zero => rw [execute,Nat.zero_add]
  | succ t ih => rw [execute,Nat.succ_add,ih];rfl

private theorem layouts (z : Triple) :
    z.index<8 ∧ extract initial z.index=z := by
  rcases z with ⟨a,b,c⟩;decide +revert +kernel

private theorem driver : ∀ i : Fin 19, ∀ k : Fin 8,
    bit 8 initial (3+i.val) k.val=drive.testBit ((i.val+18)%19) := by decide +kernel

private def Good (x : Row) (j : Int) (n r k : Nat) :=
  ∀ i : Nat, i<3+2*n → x (j-2+↑i)=bit 8 r (col i) k

variable {x : Row} {j : Int} {r n k : Nat}

private theorem loaded (h : Power x j) (size : n≤18525) :
    Good x j n initial (reg x j).index := by
  have z := (layouts (reg x j)).2
  intro i hi
  by_cases sm : i<3
  · rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · simpa [reg,extract,col] using (congrArg Triple.high z).symm
    · rw [show j-2+↑(1:Nat)=j-1 by omega]
      exact (congrArg Triple.low z).symm
    rw [show j-2+↑(2:Nat)=j by omega]
    exact (congrArg Triple.addr z).symm
  have a : x (j-2+↑i)=ground (j-2+↑i-(j+1+1)) := by
    by_cases e : i=3
    · rw [e,show j-2+↑(3:Nat)=j+1 by omega,h.key,show j+1-(j+1+1)= -1 by omega]
      rfl
    exact h.bank _ (by omega) (by omega)
  rw [a,ground,pattern,col,if_neg sm,
    show ((j-2+↑i-(j+1+1))%19).toNat=((i-3)%19+18)%19 by omega]
  exact (driver ⟨(i-3)%19,by omega⟩ ⟨_,(layouts (reg x j)).1⟩).symm

private theorem unfolded (r : Nat) (hk : k<8) (i u : Nat) (hu : u≤2) :
    bit 8 (wide r) (col i+u) k = bit 8 r (col (i+u)) k := by
  by_cases lt : col i+u<22
  · rw [wide,join_left hk lt,show col i+u=col (i+u) by unfold col at *;split at lt <;> split <;> split <;> omega]
  rw [wide,join_right (by omega),bit,bit,Nat.testBit_shiftRight]
  congr 1;unfold col at *;split at lt <;> split <;> split <;> omega

private theorem Good.step (h : Good x j (n+1) r k) (hk : k<8) :
    Good (frame x 1) j n (advance r) k := by
  intro i hi
  have fit : col i<22 := by unfold col;split <;> omega
  rw [tick,show j-2+↑i+1=j-2+↑(i+1) by omega,show j-2+↑i+2=j-2+↑(i+2) by omega,
    h _ (by omega),h _ (by omega),h _ (by omega)]
  have cut : bit 8 (advance r) (col i) k = bit 8 (update 8 (wide r)) (col i) k := by
    simp [bit,advance,show 8*col i+k<176 by omega]
  rw [cut,update_bit,unfolded _ hk i 1 (by decide),unfolded _ hk i 2 (by decide)]
  have z := unfolded r hk i 0 (by decide)
  simp only [Nat.add_zero] at z
  rw [z];rfl

private theorem Good.done (h : Good x j n r k) (hk : k<8) :
    reg (frame x n) j = extract (execute r n) k := by
  induction n generalizing x r with
  | zero =>
    rw [origin,execute,reg,extract]
    have a := h 2 (by decide)
    have b := h 1 (by decide)
    rw [show j-2+↑(2:Nat)=j by omega] at a
    rw [show j-2+↑(1:Nat)=j-1 by omega] at b
    rw [a,b]
    have e := h 0 (by decide)
    simp only [Int.natCast_zero,Int.add_zero] at e
    rw [e];rfl
  | succ n ih =>
    rw [execute,show n+1=1+n by omega,add]
    exact ih (h.step hk)

theorem exact_run (h : Power x j) (le : n≤18525) :
    reg (frame x n) j = extract (execute initial n) (reg x j).index :=
  (loaded h le).done (layouts _).1

end Rule30.Rotor.Retain.Orbit
