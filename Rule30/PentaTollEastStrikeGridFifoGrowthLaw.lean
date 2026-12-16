import Rule30.PentaTollEastStrikeGridFifoArchive

/-! A family of unaligned cyclic tag programs. The table has any positive
even size. Every even instruction appends a positive, individually chosen
number of copies of 1111000. Odd instructions append nothing. Every
generated block produces at least two blocks on the same queue. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Growth
set_option Elab.async false
set_option maxHeartbeats 1900000
set_option maxRecDepth 670

def bit (i : Nat) := decide (i%7<4)
def strip (d n : Nat) := List.ofFn fun i : Fin n => bit (d+i.val)
def blocks (n : Nat) := strip 0 (7*n)

structure Table where
  pairs : Nat
  pos : 0<pairs
  extra : Fin (2*pairs) → Nat

def program (a : Table) : CTS.Program where
  size := 2*a.pairs
  positive := by have := a.pos;omega
  rules i := if i.val%2=0 then blocks (a.extra i+1) else []

def phase (a : Table) (k : Nat) : Fin (2*a.pairs) :=
  ⟨k%(2*a.pairs),Nat.mod_lt _ (by have := a.pos;omega)⟩
def config (a : Table) (k : Nat) (v : List Bool) : CTS.Config (program a) := ⟨phase a k,v⟩
def active (k : Nat) (b : Bool) := b && Cyclic.active k
def emit (a : Table) (k : Nat) (b : Bool) := if active k b then a.extra (phase a k)+1 else 0

def source (w : List Bool) (k : Nat) :=
  if h : k<w.length then w[k] else bit (k-w.length)
def made (a : Table) (w : List Bool) : Nat → Nat
  | 0 => 0
  | k+1 => made a w k+emit a k (source w k)
def existsAt (w : List Bool) (k : Nat) := k<w.length ∨ Cyclic.flag w w.length=true

def size (a : Table) (w : List Bool) (k : Nat) :=
  if k≤w.length ∨ Cyclic.flag w w.length=true then 7*made a w k-(k-w.length) else 0

def tape (a : Table) (w : List Bool) (k : Nat) :=
  w.drop k ++ strip (k-w.length) (size a w k)

def pairTable : Table := ⟨1,by decide,fun _ => 0⟩

variable {a : Table} {w : List Bool} {k n d : Nat}

theorem literal : blocks 1=[true,true,true,true,false,false,false] := by decide +kernel

theorem zero (d : Nat) : strip d 0=[] := by simp [strip]

theorem widths (d n : Nat) : (strip d n).length=n := List.length_ofFn

theorem pop (d n : Nat) : strip d (n+1)=bit d::strip (d+1) n := by
  rw [strip,strip,List.ofFn_succ]
  congr 2
  funext i
  dsimp only [Fin.val_succ]
  rw [show d+(i.val+1)=d+1+i.val by omega]

theorem combine (d n r : Nat) (e : (d+n)%7=0) :
    strip d (n+7*r)=strip d n ++ blocks r := by
  induction n generalizing d with
  | zero =>
    rw [Nat.zero_add,zero,List.nil_append,strip,blocks,strip]
    congr 1
    funext i
    rw [Nat.add_zero] at e
    rw [bit,bit,Nat.add_mod,e,Nat.zero_add,Nat.zero_add,Nat.mod_mod]
  | succ n ih =>
    rw [Nat.succ_add,pop,pop,List.cons_append,ih _ (by omega)]

theorem tick (a : Table) (k : Nat) (b : Bool) (v : List Bool) :
    CTS.next (config a k (b::v))=config a (k+1) (v ++ blocks (emit a k b)) := by
  have u : (⟨((phase a k).val+1)%(2*a.pairs),Nat.mod_lt _ (program a).positive⟩ : Fin (2*a.pairs))=
      phase a (k+1) := by
    apply Fin.ext
    change (k%(2*a.pairs)+1)%(2*a.pairs)=(k+1)%(2*a.pairs)
    exact Nat.mod_add_mod _ _ _
  have h : (phase a k).val%2=k%2 := Nat.mod_mod_of_dvd k (Nat.dvd_mul_right _ _)
  have z : blocks 0=[] := zero _
  rw [config,config,CTS.next]
  change (⟨⟨((phase a k).val+1)%(2*a.pairs),Nat.mod_lt _ (program a).positive⟩,if b then v++(if (phase a k).val%2=0 then blocks (a.extra (phase a k)+1) else [])
      else v⟩ : CTS.Config (program a))=_
  rw [u,h]
  cases b <;> by_cases e : k%2=0 <;> simp [emit,active,Cyclic.active,z,e]

theorem seen (a : Table) (l : k≤w.length) : 0<made a w k ↔ Cyclic.flag w k=true := by
  induction k with
  | zero => simp [made,Cyclic.flag,Cyclic.count]
  | succ k ih =>
    rw [made,source,dif_pos (by omega),Cyclic.update (by omega),Bool.or_eq_true,←ih (by omega),emit,active]
    cases w[k] && Cyclic.active k <;> simp <;> omega

theorem stepLow (a : Table) (w : List Bool) (k : Nat) : made a w k≤made a w (k+1) :=
  by rw [made];omega

theorem later (a : Table) (w : List Bool) {i j : Nat} (l : i≤j) :
    made a w i≤made a w j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans (ih (by omega)) (stepLow _ _ _)

theorem produce (a : Table) (l : w.length≤k)
    (e : k%2=0) (f : (k-w.length)%7<4) : made a w k+1≤made a w (k+1) := by
  simp [made,source,show ¬k<w.length by omega,emit,active,Cyclic.active,bit,e,f]

theorem double (a : Table) (l : w.length≤k) (e : (k-w.length)%7=0) :
    made a w k+2≤made a w (k+7) := by
  by_cases p : k%2=0
  · have := produce a l p (by omega)
    have := later a w (show k+1≤k+2 by omega)
    have := produce a (show w.length≤k+2 by omega) (by omega) (by omega)
    have := later a w (show k+2+1≤k+7 by omega)
    omega
  have := stepLow a w k
  have := produce a (show w.length≤k+1 by omega) (by omega) (by omega)
  have := later a w (show k+1+1≤k+3 by omega)
  have := produce a (show w.length≤k+3 by omega) (by omega) (by omega)
  have := later a w (show k+3+1≤k+7 by omega)
  omega

theorem accumulated (a : Table) (w : List Bool) (d : Nat) :
    made a w w.length+2*d≤made a w (w.length+7*d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show w.length+7*(d+1)=w.length+7*d+7 by omega]
    have := double a (show w.length≤w.length+7*d by omega) (by omega)
    omega

theorem growing (a : Table) (w : List Bool) (e : Cyclic.flag w w.length=true) (l : w.length≤k) :
    7*made a w w.length+14*((k-w.length)/7)≤7*made a w k ∧ k-w.length<7*made a w k := by
  have := (seen a (Nat.le_refl _)).mpr e
  have := accumulated a w ((k-w.length)/7)
  have := later a w (show w.length+7*((k-w.length)/7)≤k by omega)
  omega

theorem grows (a : Table) (w : List Bool) (e : Cyclic.flag w w.length=true) (n : Nat) :
    7*(n+1)≤(tape a w (w.length+7*n)).length := by
  rw [tape,List.length_append,widths,size,if_pos (.inr e)]
  have := (seen a (Nat.le_refl _)).mpr e
  have := accumulated a w n
  omega

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Growth
