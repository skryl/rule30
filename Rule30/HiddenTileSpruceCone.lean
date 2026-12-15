import Rule30.HiddenTileSpruceBack

/-! Identify every cell of the finite detector cone with the
existing Spruce encoding, including its periodic eastern tail. -/
namespace Rule30.HiddenTile.Spruce.Plate
open Ruler (frame)
open Pine (source)
set_option exponentiation.threshold 24000
variable {n i : Nat}

theorem columns_eq (n : Nat) : (columns n).2=Mast.column n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [columns,Mast.column,←ih]

theorem columns_step (n : Nat) :
    (columns (n+1)).1=2^1*(columns n).1+(Mast.west 0 n).toNat := by
  rw [columns,Mast.west,←columns_eq]

theorem columns_bit (h : i<n) :
    (columns n).1.testBit i=Mast.west 0 (n-i-1) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [columns_step,Nat.testBit_two_pow_mul_add _
      (show (Mast.west 0 n).toNat<2^1 by cases Mast.west 0 n <;> decide)]
    by_cases e : i<1
    · rw [if_pos e,show i=0 by omega,show n+1-0-1=n by omega]
      cases Mast.west 0 n <;> decide
    rw [if_neg e,ih (by omega),show n+1-i-1=n-(i-1)-1 by omega]

theorem tiles_bit (h : i<26*n) : (tiles n).testBit i=(tile false).testBit (i%26) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [tiles,Nat.testBit_two_pow_mul_add _ (show tile false<2^26 by decide)]
    by_cases e : i<26
    · rw [if_pos e,Nat.mod_eq_of_lt e]
    rw [if_neg e,ih (by omega),show (i-26)%26=i%26 by omega]

theorem known (b : Bool) : Strip (load b) (-4321) 8661 (upper b) := by
  intro i hi
  rw [installed b _ (by omega),Pine.source,if_neg (by omega),Mast.row,upper,
    Nat.testBit_two_pow_mul_add _ small.2.1]
  by_cases e : i<4321
  · rw [if_pos (by omega),if_pos e,←wall_eq,columns_bit e]
    congr 1;omega
  rw [if_neg (by omega),if_neg e,show ((-4321:Int)+↑i).toNat=i-4321 by omega]

theorem result (b : Bool) :
    Strip (frame (load b) 4323) (-12000) 7679 (2^7678*b.toNat+middle) := by
  have a := Pine.Ready.output (installed b)
  have g : Lower (run (load b) 4323) := a.2
  intro i hi
  rw [Nat.testBit_two_pow_mul_add _ small.2.2.1,frame,
    show (-12000:Int)+↑i+↑(4323:Nat)= -7677+↑i by omega]
  by_cases e : i<7678
  · rw [if_pos e,data g _ e]
  rw [if_neg e,show i=7678 by omega,
    show (-7677:Int)+↑(7678:Nat)=1 by decide,a.1]
  cases b <;> decide

theorem western (b : Bool) : Strip (load b) (-12000) 7679 low := by
  have u := result b
  rw [←release] at u
  have d := determined (n:=4323) (m:=7679) (p:=plate b) (j:= -12000) (x:=load b)
  have h : Strip (load b) (-12000) 7679 (plate b) := by
    apply d
    · intro i l r
      rw [plate,Nat.testBit_two_pow_mul_add _ small.1,if_neg (by omega),
        show (-12000:Int)+↑i= -4321+↑(i-7679:Nat) by omega,known b _ (by omega)]
    intro i l
    rw [u _ l,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  intro i l
  rw [h _ l,plate,Nat.testBit_two_pow_mul_add _ small.1,if_pos l]

theorem eastern (b : Bool) : Strip (load b) 4340 4680 east := by
  intro i hi
  have v : load b (4340+↑i)=Station.code.right.read ((4340:Int)+↑i-4340).toNat :=
    Register.abovePatch (fun _ => 6610) (fun _ => 4340) board [b] _
      (by change (4340:Int)≤4340+↑i;omega) (by change (0:Int)≤4340;decide)
  rw [v,show ((4340:Int)+↑i-4340).toNat=i by omega,←east_eq,tiles_bit (by omega)]
  simp only [Station.code,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]

theorem complete (b : Bool) : Strip (load b) (-12000) 21020 (full b) := by
  intro i hi
  rw [full,Nat.testBit_two_pow_mul_add _ (small.2.2.2 b)]
  by_cases e : i<16340
  · rw [if_pos e,plate,Nat.testBit_two_pow_mul_add _ small.1]
    by_cases w : i<7679
    · rw [if_pos w,western b _ w]
    rw [if_neg w,show (-12000:Int)+↑i= -4321+↑(i-7679:Nat) by omega,known b _ (by omega)]
  rw [if_neg e,show (-12000:Int)+↑i=4340+↑(i-16340:Nat) by omega,eastern b _ (by omega)]

end Rule30.HiddenTile.Spruce.Plate
