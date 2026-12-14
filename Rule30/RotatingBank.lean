import Rule30.RotatingDriver

/-!
A five-cell bank against a 19-site periodic driver. The first eighty
ticks read the selected data cell into an accumulator and write the
complement back to that cell. The full period changes the address on
the stepping branch. A write made by the short instruction changes the
data selected by the next instruction.
-/
namespace Rule30.Rotor
open Ruler Plan.Packed

structure Bank where
  mode : Bool
  address : Bool
  low : Bool
  high : Bool
  target : Bool
  deriving DecidableEq, Repr

def observe (x : Row) (j : Int) : Bank :=
  ⟨x j,x (j-1),x (j-2),x (j-3),x (j-4)⟩

def Bank.selected (z : Bank) := if z.address then z.high else z.low

/-- Read before writing. The bank toggles exactly the selected cell. -/
def Bank.instruction (z : Bank) : Bank :=
  ⟨!z.mode,z.address ^^ z.mode,z.low ^^ (!z.address),z.high ^^ z.address,z.target ^^ z.selected⟩

/-- Net update over one full period of the control stream. -/
def Bank.cycle (z : Bank) : Bank :=
  let a := z.mode
  let s := z.address
  let x := z.low
  let y := z.high
  ⟨a,s ^^ (!a),x ^^ (a && !s), y ^^ !(x && !(s ^^ a)),
    z.target ^^ y ^^ (y && x) ^^ s ^^ (y && s) ^^ a ^^ (x && a)⟩

def Bank.number (z : Bank) :=
  z.target.toNat + 2*z.high.toNat + 4*z.low.toNat + 8*z.address.toNat + 16*z.mode.toNat


/-- A section of the control stream to the right of the bank. -/
def Powered (x : Row) (j : Int) (n : Nat) :=
  ∀ k, j<k → k≤j+2*n → x k = ground (k-(j+1))

private def col (i : Nat) := if i<5 then i else 5+(i-5)%19
private def wide (r : Nat) := join 32 24 r (r >>> 160)
private def advance (r : Nat) := update 32 (wide r) &&& ones 768

private def execute (r : Nat) : Nat → Nat
  | 0 => r
  | t+1 => execute (advance r) t

private def initial := 0xffffffffffffffffffffffffffffffff00000000ffffffff000000000000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffff0000ff00ff00f0f0f0f0ccccccccaaaaaaaa
private def short := 0xffffffff00000000ffffffff00000000ffffffffffffffffffffffff0000000000000000ffffffffffffffff00000000ffffffff000000000000000000000000000000000000ffff00ffff00f00ff00f33cc33cc665a665a
private def long := 0xffffffffffffffffffffffffffffffff00000000ffffffff000000000000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffff0000ff0000fff00ff0f0c33333c39aa995a6

private def extract (r k : Nat) : Bank :=
  ⟨bit 32 r 4 k,bit 32 r 3 k,bit 32 r 2 k,bit 32 r 1 k,bit 32 r 0 k⟩

private theorem layouts (z : Bank) :
    z.number<32 ∧ extract initial z.number=z ∧
    extract short z.number=z.instruction ∧ extract long z.number=z.cycle := by
  rcases z with ⟨a,b,c,d,e⟩;decide +revert +kernel

private theorem driver : ∀ i : Fin 19, ∀ k : Fin 32,
    bit 32 initial (5+i.val) k.val=drive.testBit i.val := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 6000000 in
private theorem checked : execute initial 80=short ∧ execute initial 3705=long := by
  decide +kernel

private def Good (x : Row) (j : Int) (n r k : Nat) :=
  ∀ i : Nat, i<5+2*n → x (j-4+↑i)=bit 32 r (col i) k

variable {x : Row} {j : Int} {r n k : Nat}

private theorem loaded (h : Powered x j n) :
    Good x j n initial (observe x j).number := by
  have z := (layouts (observe x j)).2.1
  intro i hi
  by_cases sm : i<5
  · rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl
    · simpa [observe,extract,col] using (congrArg Bank.target z).symm
    · rw [show j-4+↑(1:Nat)=j-3 by omega]
      exact (congrArg Bank.high z).symm
    · rw [show j-4+↑(2:Nat)=j-2 by omega]
      exact (congrArg Bank.low z).symm
    · rw [show j-4+↑(3:Nat)=j-1 by omega]
      exact (congrArg Bank.address z).symm
    rw [show j-4+↑(4:Nat)=j by omega]
    exact (congrArg Bank.mode z).symm
  rw [h _ (by omega) (by omega),ground,pattern,col,if_neg sm,
    show ((j-4+↑i-(j+1))%19).toNat=(i-5)%19 by omega]
  exact (driver ⟨(i-5)%19,by omega⟩ ⟨_,(layouts (observe x j)).1⟩).symm

private theorem unfolded (r : Nat) (hk : k<32) (i u : Nat) (hu : u≤2) :
    bit 32 (wide r) (col i+u) k = bit 32 r (col (i+u)) k := by
  by_cases lt : col i+u<24
  · rw [wide,join_left hk lt,show col i+u=col (i+u) by unfold col at *;split at lt <;> split <;> split <;> omega]
  rw [wide,join_right (by omega),bit,bit,Nat.testBit_shiftRight]
  congr 1;unfold col at *;split at lt <;> split <;> split <;> omega

private theorem Good.step (h : Good x j (n+1) r k) (hk : k<32) :
    Good (frame x 1) j n (advance r) k := by
  intro i hi
  have fit : col i<24 := by unfold col;split <;> omega
  rw [tick,show j-4+↑i+1=j-4+↑(i+1) by omega,show j-4+↑i+2=j-4+↑(i+2) by omega,
    h _ (by omega),h _ (by omega),h _ (by omega)]
  have cut : bit 32 (advance r) (col i) k = bit 32 (update 32 (wide r)) (col i) k := by
    simp [bit,advance,show 32*col i+k<768 by omega]
  rw [cut,update_bit,unfolded _ hk i 1 (by decide),unfolded _ hk i 2 (by decide)]
  have z := unfolded r hk i 0 (by decide)
  simp only [Nat.add_zero] at z
  rw [z]
  rfl

private theorem Good.done (h : Good x j n r k) (hk : k<32) :
    observe (frame x n) j = extract (execute r n) k := by
  induction n generalizing x r with
  | zero =>
    rw [origin,execute,observe,extract]
    have a := h 4 (by decide)
    have b := h 3 (by decide)
    have c := h 2 (by decide)
    have d := h 1 (by decide)
    rw [show j-4+↑(4:Nat)=j by omega] at a
    rw [show j-4+↑(3:Nat)=j-1 by omega] at b
    rw [show j-4+↑(2:Nat)=j-2 by omega] at c
    rw [show j-4+↑(1:Nat)=j-3 by omega] at d
    rw [a,b,c,d]
    have e := h 0 (by decide)
    simp only [Int.natCast_zero,Int.add_zero] at e
    rw [e];rfl
  | succ n ih =>
    rw [execute,show n+1=1+n by omega,add]
    exact ih (h.step hk)

theorem Powered.shrink {m : Nat} (h : Powered x j n) (lt : m≤n) : Powered x j m :=
  fun i hi e => h i hi (by omega)

theorem Powered.instruction (h : Powered x j 80) :
    observe (frame x 80) j = (observe x j).instruction := by
  have c := layouts (observe x j)
  rw [(loaded h).done c.1,checked.1]
  exact c.2.2.1

theorem Powered.cycle (h : Powered x j 3705) :
    observe (frame x 3705) j = (observe x j).cycle := by
  have c := layouts (observe x j)
  rw [(loaded h).done c.1,checked.2]
  exact c.2.2.2

theorem Powered.again (h : Powered x j (3705+n)) : Powered (frame x 3705) j n := by
  intro i hi endp
  have a : frame x 3705 i = frame (fun k => ground (k+(-(j+1)))) 3705 i := by
    apply light_cone
    intro k lo up
    rw [h k (by omega) (by omega)]
    rfl
  rw [a,shift_frame,returns]
  rfl


/-- The 780-tick phase shifts the entire driver by three sites. For the
upper bank used in the two-bank circuit it restores the top four wires
and complements only the target. -/
private def part := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000ffffffff000000000000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffffffff0000ff00ff00f00f0ff0cc33cc335a9996aa

set_option maxRecDepth 8000 in
private theorem partial_check : execute initial 780=part := by decide +kernel

theorem Powered.partial (h : Powered x j 780) {a b : Bool}
    (z : observe x j=⟨true,true,true,a,b⟩) :
    observe (frame x 780) j=⟨true,true,true,a,!b⟩ := by
  rw [(loaded h).done (layouts (observe x j)).1,partial_check,z]
  exact (show ∀ a b, extract part (Bank.mk true true true a b).number =
    ⟨true,true,true,a,!b⟩ by decide +kernel) a b

/-- At 1,755 ticks the driver has shifted by two places. The
overlapping bank now sees the old high cell as its address. -/
private def shifted := 0xffffffffffffffffffffffffffffffffffffffffffffffff00000000ffffffff000000000000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffffffffffffffff0000ff00ff00f0f0f00fcc3ccc3c656a599a

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
private theorem shift_check : execute initial 1755=shifted := by decide +kernel

theorem Powered.middle (h : Powered x j 1755) {a b : Bool}
    (z : observe x j=⟨true,true,true,a,b⟩) :
    observe (frame x 1755) j=⟨true,true,true,a,b ^^ a⟩ := by
  rw [(loaded h).done (layouts (observe x j)).1,shift_check,z]
  exact (show ∀ a b, extract shifted (Bank.mk true true true a b).number =
    ⟨true,true,true,a,b ^^ a⟩ by decide +kernel) a b

end Rule30.Rotor
