import Rule30.PentaMirrorRollMap
import Rule30.PentaMirrorRollRay
import Rule30.PentaMirrorLane

/-! A grouping of a single ordinary Rule 30 row. Negative cells
stay in their original order. Each nonnegative group contains
between one and 27 consecutive cells. Only neighbors are needed
to advance the grouping. -/
namespace Rule30.Penta.Mirror.Roll
set_option Elab.async false
set_option maxRecDepth 4096


structure Strip where
  left : Bits
  right : Nat → Bits

def pack (D N : Nat) (x : Row) : Strip :=
  ⟨fun k => x (-1-k),fun i j => if j<size D N i then x (↑(base D N i)+(j:Int)) else false⟩

def beforeCell (w : Nat → Nat) (s : Strip) (i j : Nat) :=
  if j=0 then
    if i=0 then s.left 0 else s.right (i-1) (w (i-1)-1)
  else s.right i (j-1)

def afterCell (w : Nat → Nat) (s : Strip) (i j : Nat) :=
  if j+1=w i then s.right (i+1) 0 else s.right i (j+1)

def turn (w : Nat → Nat) (s : Strip) : Strip :=
  let left := fun k => localRule (s.left (k+1)) (s.left k)
      (if k=0 then s.right 0 0 else s.left (k-1))
  let right := fun i j => if j<w i then localRule (beforeCell w s i j)
      (s.right i j) (afterCell w s i j) else false
  ⟨left,right⟩

variable {D N i j : Nat} (g : Good D N)
include g

theorem advanceBase (i : Nat) : base D N (i+1)=base D N i+size D N i := by
  have a := (widths g i).1
  unfold size at *
  omega

theorem small (x : Row) (i j : Nat) (h : 27≤j) : (pack D N x).right i j=false := by
  have := (widths g i).2
  simp [pack,show ¬j<size D N i by omega]

theorem coversAll (n : Nat) : ∃i j,j<size D N i ∧ n=base D N i+j := by
  induction n with
  | zero =>
    have a := (widths g 0).1
    exact ⟨0,0,by omega,rfl⟩
  | succ n ih =>
    obtain ⟨u,v,b,e⟩ := ih
    by_cases h : v+1<size D N u
    · exact ⟨u,v+1,h,by omega⟩
    exact ⟨u+1,0,(widths g _).1,by rw [advanceBase g];omega⟩

theorem west (x : Row) (i j : Nat) (b : j<size D N i) :
    beforeCell (size D N) (pack D N x) i j=x (↑(base D N i)+(j:Int)-1) := by
  rw [beforeCell]
  by_cases a : j=0
  · rw [if_pos a,a]
    cases i with
    | zero => rfl
    | succ i =>
      have u := (widths g i).1
      simp only [if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,pack,
        if_pos (show size D N i-1<size D N i by omega),advanceBase g i]
      congr 1;omega
  simp only [if_neg a,pack,if_pos (show j-1<size D N i by omega)]
  congr 1;omega

theorem east (x : Row) (i j : Nat) (b : j<size D N i) :
    afterCell (size D N) (pack D N x) i j=x (↑(base D N i)+(j:Int)+1) := by
  rw [afterCell]
  split
  · have u := (widths g (i+1)).1
    simp only [pack,if_pos (show 0<size D N (i+1) from u),advanceBase g i]
    congr 1;omega
  simp only [pack,if_pos (show j+1<size D N i by omega)]
  congr 1

theorem physical (x : Row) :
    turn (size D N) (pack D N x)=pack D N (step x) := by
  have a : (turn (size D N) (pack D N x)).left=(pack D N (step x)).left := by
    funext k
    have v : 0<size D N 0 := (widths g _).1
    simp only [turn,pack,step,if_pos v,show base D N 0=0 by rfl]
    cases k with
    | zero => rfl
    | succ k =>
      rw [if_neg (Nat.succ_ne_zero _)]
      congr 2 <;> omega
  have b : (turn (size D N) (pack D N x)).right=(pack D N (step x)).right := by
    funext i j
    by_cases h : j<size D N i
    · simp only [turn,if_pos h,west g _ _ _ h,east g _ _ _ h]
      simp only [pack,if_pos h,step]
    simp only [turn,pack,if_neg h]
  have ext (u v : Strip) (l : u.left=v.left) (r : u.right=v.right) : u=v := by
    cases u;cases v;congr
  exact ext _ _ a b

end Rule30.Penta.Mirror.Roll
