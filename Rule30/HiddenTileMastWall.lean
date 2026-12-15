import Rule30.HiddenTileAcornState

/-! The western half is installed only at tick zero. Both
settings of the stationary register preserve its columns. -/
namespace Rule30.HiddenTile.Mast

def clock (p : Nat) := (0x377f:Nat).testBit p
def shield (p : Nat) := (0:Nat).testBit p

def turn (z : Nat) := ((z>>>1) &&& 8191) ||| ((z &&& 1)<<<13)
def predecessor (z : Nat × Nat) := (turn z.1 ^^^ (z.1 ||| z.2),z.1)

def column : Nat → Nat × Nat
  | 0 => (0x377f,0)
  | n+1 => predecessor (column n)

def west (p n : Nat) := (column n).1.testBit p
def West (x : Row) (p : Nat) := ∀ n : Nat, x (-1-↑n)=west p n

theorem turned (z p : Nat) (l : p<14) :
    (turn z).testBit p=z.testBit ((p+1)%14) := by
  rw [turn,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
    show 8191=2^13-1 by decide,Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft,Nat.testBit_and]
  by_cases h : p<13
  · simp [h,show ¬13≤p by omega,show 1+p=(p+1)%14 by omega]
  rw [show p=13 by omega]
  simp

theorem back (n p : Nat) (l : p<14) :
    west p (n+1)=(west ((p+1)%14) n ^^ (west p n || (column n).2.testBit p)) := by
  simp only [west,column,predecessor,Nat.testBit_xor,Nat.testBit_or,turned _ _ l]

variable {x : Row} {p : Nat}

theorem West.pin (h : West x p) : x (-1)=clock p := h 0

theorem West.next (h : West x p) (l : p<14)
    (z : (clock p || x 0)=(clock p || shield p)) : West (step x) ((p+1)%14) := by
  intro n
  have c : (x (-1-↑n) || x (-1-↑n+1))=(west p n || (column n).2.testBit p) := by
    cases n with
    | zero =>
      rw [show (-1: Int)-↑(0:Nat)= -1 by decide,h.pin,show (-1:Int)+1=0 by decide]
      exact z
    | succ n =>
      rw [show (-1:Int)-↑(n+1)+1= -1-↑n by omega,h n,h (n+1)]
      rfl
  rw [step,localRule,c,show (-1:Int)-↑n-1= -1-↑(n+1) by omega,h _,back _ _ l]
  simp


set_option maxRecDepth 5000 in
theorem returns : column (1+728)=column 1 := by
  decide +kernel

theorem repeats (i : Nat) : column (1+i+728)=column (1+i) := by
  induction i with
  | zero => exact returns
  | succ n ih =>
    rw [show 1+(n+1)+728=1+n+728+1 by omega,column,ih,
      show 1+(n+1)=1+n+1 by omega,column]

def left : Period := ⟨List.ofFn (fun i : Fin 728 => west 0 (1+i.val)),
  by rw [List.length_ofFn];decide⟩

theorem wrapped (n : Nat) : column (1+n%728)=column (1+n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases l : n<728
    · rw [Nat.mod_eq_of_lt l]
    have q := ih (n-728) (by omega)
    rw [show (n-728)%728=n%728 by omega] at q
    rw [q,←repeats (n-728),show 1+(n-728)+728=1+n by omega]

theorem exterior (n : Nat) : left.read n=west 0 (1+n) := by
  simp only [left,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,west,wrapped]

def row (z : Nat) (i : Int) :=
  if i<0 then west 0 (-1-i).toNat else z.testBit i.toNat

theorem row.western (z : Nat) : West (row z) 0 := by
  intro n
  rw [row,if_pos (by omega),show (-1-(-1-↑n:Int)).toNat=n by omega]

theorem row.reads (z n : Nat) : Acorn.Reads (row z) n z := by
  intro i _
  rw [row,if_neg (by omega),show (↑i:Int).toNat=i by omega]

def code (f : List Bool → Nat) : Encoding where
  left := left
  right := ⟨[false],by decide⟩
  start _ := -1
  data v := List.ofFn fun i : Fin (1+(f v).log2+1) => row (f v) (-1+↑i.val)

theorem encoded (f : List Bool → Nat) (v : List Bool) :
    (code f).row v=row (f v) := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i l
    rw [exterior,row,if_pos (by omega)]
    congr 1
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show (-1:Int)+↑(i-(-1)).toNat=i by omega]
  rename_i l
  rw [List.length_ofFn] at l
  have r : f v<2^i.toNat :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
  rw [row,if_neg (by omega),Nat.testBit_lt_two_pow r]
  simp [Period.read]

end Rule30.HiddenTile.Mast
