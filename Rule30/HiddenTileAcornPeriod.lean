import Rule30.HiddenTileAcornTrace

/-! A finite initialization with a common 13123-cell periodic
left exterior. All cells to the right of the chosen input are zero. -/
namespace Rule30.HiddenTile.Acorn

def shift (x : Nat × Nat) : Nat → Nat × Nat
  | 0 => x
  | n+1 => predecessor (shift x n)

def sample (i : Nat) : Nat × Nat :=
  let u := 0x1610885252a613e6d2483639e81c84684c9a98aaced3c09aea72de6e891ea63447bddba58cd9b39fd8a840429bed32486d8cbf384b808d4f1079205f04a3e89bb873941daa7044f39bb4c958b224e050ba3ddaae09afe42d7a356918bd6b3cd228826a75af233da2b954424ff56b5bb9b9c98d9e51f3a3d4099c0bad4729eb5063abdf29b15fdc97c0cf54c9a3f6b52c2726e7d096ca05f2bbdc79294906e72c10c4265e17a5963adc5090b33b83889828b6f3f39219580d374e2e5e0e77c22535cd35bc2db4718ae11c2e3e16a4a37797eba42469d6913cbfc48b80d7025cf1edc3ca0d483baf184ad3cd3ad77abdf31e848b313b399499dd96accd733a511c99de43835d088bcc02780bcb0f2d4d9d276d4cba6e1d9b634e152a237cec6f37ad20b1a768dcf36ec23573bc9f2988be87b386d106f4add63bae90c2475e694000027ffee>>>(44*i)
  (u%2^22,(u>>>22)%2^22)

theorem shifted (j n : Nat) : shift (column j) n=column (j+n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [shift,ih,show j+(n+1)=j+n+1 by omega,column]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem columns : ∀ i : Fin 58, shift (sample i.val) 259=sample (i.val+1) := by
  decide +kernel

theorem matchSample {i : Nat} (l : i≤58) : column (259*i)=sample i := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    rw [Nat.mul_succ,←shifted,ih (by omega)]
    exact columns ⟨i,by omega⟩

theorem returns : column (2072+13123)=column 2072 := by
  rw [show 2072+13123=259*58+173 by decide,←shifted,matchSample (by decide),
    show 2072=259*8 by decide,matchSample (by decide)]
  decide +kernel

theorem repeats (i : Nat) : column (2072+i+13123)=column (2072+i) := by
  induction i with
  | zero => exact returns
  | succ n ih =>
    rw [show 2072+(n+1)+13123=2072+n+13123+1 by omega,column,ih,
      show 2072+(n+1)=2072+n+1 by omega,column]

def left : Period := ⟨List.ofFn (fun i : Fin 13123 => west 0 (2072+i.val)),
  by rw [List.length_ofFn];decide⟩

theorem wrapped (n : Nat) : column (2072+n%13123)=column (2072+n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases l : n<13123
    · rw [Nat.mod_eq_of_lt l]
    have q := ih (n-13123) (by omega)
    rw [show (n-13123)%13123=n%13123 by omega] at q
    rw [q,←repeats (n-13123),show 2072+(n-13123)+13123=2072+n by omega]

theorem exterior (n : Nat) : left.read n=west 0 (2072+n) := by
  simp only [left,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,west,wrapped]

def row (z : Nat) (i : Int) :=
  if i<0 then west 0 (-1-i).toNat else z.testBit i.toNat

theorem row.western (z : Nat) : West (row z) 0 := by
  intro n
  rw [row,if_pos (by omega),show (-1-(-1-↑n:Int)).toNat=n by omega]

theorem row.reads (z n : Nat) : Reads (row z) n z := by
  intro i _
  rw [row,if_neg (by omega),show (↑i:Int).toNat=i by omega]

def code (f : List Bool → Nat) : Encoding where
  left := left
  right := ⟨[false],by decide⟩
  start _ := -2072
  data v := List.ofFn fun i : Fin (2072+(f v).log2+1) => row (f v) (-2072+↑i.val)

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
    rw [show (-2072:Int)+↑(i-(-2072)).toNat=i by omega]
  rename_i l
  rw [List.length_ofFn] at l
  have r : f v<2^i.toNat :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
  rw [row,if_neg (by omega),Nat.testBit_lt_two_pow r]
  simp [Period.read]

end Rule30.HiddenTile.Acorn
