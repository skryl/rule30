import Rule30.Basic

namespace Rule30.ForwardLoom.B75.Pulse
set_option Elab.async false

/-! A stationary receiver needing only five cells of control. The
western field is ultimately spatially periodic with period seven and
has temporal period eight. -/

def column (n : Nat) : Nat :=
  let k := if n<9 then n else 9+(n-9)%7
  ([127,192,159,16,151,92,241,5,119,204,153,17,17,153,85,119] : List Nat)[k]!

def west (t j : Nat) := (column j).testBit (t%8)
def clock (t : Nat) := decide (t%8≠7)

theorem periodic (n : Nat) (h : 9≤n) : column (n+7)=column n := by
  unfold column
  rw [if_neg (by omega),if_neg (by omega),show (n+7-9)%7=(n-9)%7 by omega]

theorem head (t : Nat) : west t 0=clock t :=
  (by decide +kernel : ∀u : Fin 8,(column 0).testBit u.val=decide (u.val≠7))
    ⟨t%8,by omega⟩

theorem behind (t j : Nat) :
    localRule (west t (j+2)) (west t (j+1)) (west t j)=west (t+1) (j+1) := by
  have e : ∀k : Fin 16,∀u : Fin 8,localRule
      ((column (k.val+2)).testBit u.val) ((column (k.val+1)).testBit u.val)
      ((column k.val).testBit u.val)=
      (column (k.val+1)).testBit ((u.val+1)%8) := by decide +kernel
  simp only [west]
  rw [show (t+1)%8=(t%8+1)%8 by omega]
  by_cases d : j<16
  · exact e ⟨j,d⟩ ⟨_,by omega⟩
  have z (i : Nat) : column (j+i)=column (9+(j-9)%7+i) := by
    unfold column
    rw [if_neg (by omega),if_neg (by omega),show
       (j+i-9)%7=(9+(j-9)%7+i-9)%7 by omega]
  rw [z 2,z 1,show column j=column (9+(j-9)%7) from z 0]
  exact e ⟨9+(j-9)%7,by omega⟩ ⟨t%8,by omega⟩

theorem center (t : Nat) (b : Bool) (h : t%8=7 → b=false) :
    localRule (west t 1) (west t 0) b=west (t+1) 0 := by
  have e : ∀u : Fin 8,∀d : Bool,(u.val=7 → d=false) →
      localRule ((column 1).testBit u.val) ((column 0).testBit u.val) d =
        (column 0).testBit ((u.val+1)%8) := by decide +kernel
  simp only [west]
  rw [show (t+1)%8=(t%8+1)%8 by omega]
  exact e ⟨_,by omega⟩ b h

def West (x : Row) (k : Nat) := ∀j : Nat, x (-↑j)=west k j

theorem West.step {x : Row} {k : Nat} (h : West x k) (b : k%8=7 → x 1=false) :
    West (Rule30.step x) (k+1) := by
  intro j
  cases j with
  | zero =>
    have e := h 0
    simp only [Int.natCast_zero,Int.neg_zero] at e ⊢
    rw [Rule30.step,show (0:Int)-1= -↑(1:Nat) by decide,h,e]
    exact center k (x 1) b
  | succ j =>
    rw [Rule30.step,show -↑(j+1:Nat)-1= -↑(j+2:Nat) by omega,
      show -↑(j+1:Nat)+1= -↑j by omega,h,h,h]
    exact behind k j

end Rule30.ForwardLoom.B75.Pulse
