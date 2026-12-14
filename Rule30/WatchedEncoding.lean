import Rule30.WatchedMemory

namespace Rule30.Watched

def code : Encoding where
  left := ⟨[false,true,true,false,false,true,false],by decide⟩
  right := ⟨[false],by decide⟩
  start _ := 1
  data w := false::w

def pack : List Bool → Nat
  | [] => 0
  | b::w => b.toNat ||| (pack w <<< 1)

theorem first_bit (b : Bool) (w : List Bool) : (pack (b::w)).testBit 0=b := by
  cases b <;> simp [pack,Nat.testBit_or,Nat.testBit_shiftLeft]

theorem following (b : Bool) (w : List Bool) (i : Nat) :
    (pack (b::w)).testBit (i+1)=(pack w).testBit i := by
  have a : b.toNat.testBit (i+1)=false := by
    apply Nat.testBit_lt_two_pow
    have e := Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤i+1 by omega)
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  simp [pack,Nat.testBit_or,Nat.testBit_shiftLeft,a]

theorem pack_bit (w : List Bool) (i : Nat) :
    (pack w).testBit i=w[i]?.getD false := by
  induction w generalizing i with
  | nil => simp [pack]
  | cons b w ih =>
    cases i with
    | zero => exact first_bit _ _
    | succ i => simp [following,ih]

theorem terminated (w : List Bool) : Top (pack (w++[true])) w.length := by
  constructor
  · simp [pack_bit]
  intro i hi
  rw [pack_bit,List.getElem?_eq_none (by simp;omega)]
  rfl

theorem encoded (w : List Bool) : code.row w=row (pack w) := by
  funext i
  by_cases lt : i<1
  · have e : ∀ k : Fin 7, code.left.read k.val=wall 0 (-↑k.val) := by decide +kernel
    rw [Encoding.row,if_pos (show i<code.start w from lt),row,left _ _ (by omega)]
    let k : Fin 7 := ⟨(-i).toNat%7,by omega⟩
    have r : code.left.read (code.start w-i-1).toNat=code.left.read k.val := by
      unfold Period.read
      congr 1
      exact Fin.ext (show (1-i-1).toNat%7=((-i).toNat%7)%7 by omega)
    rw [r,e,wall,wall,show ((-↑k.val:Int)%7).toNat=(i%7).toNat by dsimp [k];omega]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [Encoding.row,if_neg (show ¬1+↑j<code.start w from lt),row,right]
  have u : pack w <<< 1=pack (false::w) := by simp [pack]
  rw [u,pack_bit]
  change (if h : (1+↑j-(1:Int)).toNat<(false::w).length then
      (false::w).get ⟨_,h⟩
    else code.right.read ((1+↑j-(1:Int)).toNat-(false::w).length))=_
  rw [show (1+↑j-(1:Int)).toNat=j by omega]
  by_cases h : j<(false::w).length
  · rw [dif_pos h,List.getElem?_eq_getElem h];rfl
  rw [dif_neg h,List.getElem?_eq_none (Nat.le_of_not_gt h)]
  simp [code,Period.read]

theorem encoded_iff (w : List Bool) :
    alarm.eventually (code.row w) ↔ Halts next done (pack w) := by
  rw [encoded,detects]

def decode (x : Row) (n : Nat) := List.ofFn fun i : Fin n => x (2+↑i.val)

theorem literal (w : List Bool) : decode (code.row w) w.length=w := by
  apply List.ext_getElem
  · simp [decode]
  intro i hi hj
  simp [encoded,decode,read,pack_bit,List.getElem?_eq_getElem hj]

theorem decode_word {w k : Nat} (h : live w k) (n : Nat) :
    decode (run (row w) (4*k)) n =
      List.ofFn fun i : Fin n => (word w k).testBit i.val := by
  simp [orbit h,decode,read]

theorem growing {w : List Bool} {k : Nat} (h : live (pack (w++[true])) k) :
    let x := run (code.row (w++[true])) (4*k)
    x (2+↑(w.length+4*k))=true ∧
      ∀ i>w.length+4*k, x (2+↑i)=false := by
  rw [encoded]
  exact edge_grows (terminated w) h

end Rule30.Watched
