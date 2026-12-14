import Rule30.TransitTiles

/-!
An arbitrary finite string of data blocks followed by padding and
the bridge gives a travelling wave that returns after fifteen ticks.
-/
namespace Rule30.Transit.ShortOrbits
open Arithmetic

def tile : Nat → List Nat
  | 0 => bridge
  | p+1 => padding ++ tile p

def pack (p : Nat) : Nat → Tape → List Nat
  | 0, _ => tile p
  | n+1, a => block (a 0) ++ pack p n (fun i => a (i+1))

def Closed (v : List Nat) := tip v shifted = root ∧ Valid v shifted

theorem tile_closed (p : Nat) : Closed (tile p) := by
  induction p with
  | zero => exact ⟨rfl,checked.2.2⟩
  | succ p ih =>
    rw [tile]
    exact ⟨by rw [tip_append,ih.1];rfl, Valid.append (by rw [ih.1];exact checked.2.1) ih.2⟩

theorem pack_closed (p n : Nat) (a : Tape) : Closed (pack p n a) := by
  induction n generalizing a with
  | zero => exact tile_closed p
  | succ n ih =>
    rw [pack]
    have q := ih (fun i => a (i+1))
    refine ⟨?_,Valid.append (by rw [q.1];exact checked.1 _) q.2⟩
    rw [tip_append,q.1]
    cases a 0 <;> rfl

theorem size (p n : Nat) (a : Tape) : (pack p n a).length = 31*n+33*p+30 := by
  have k : (tile p).length = 33*p+30 := by
    induction p with
    | zero => rfl
    | succ p ih =>
      rw [tile,List.length_append,ih, show padding.length = 33 from rfl]
      omega
  induction n generalizing a with
  | zero => simpa [pack] using k
  | succ n ih =>
    rw [pack,List.length_append,ih,show (block (a 0)).length = 31 by cases a 0 <;> rfl]
    omega

theorem bit (p n : Nat) (a : Tape) (i : Nat) (lt : i < n) :
    read (col (pack p n a) shifted (31*i+30)) 0 = a i := by
  induction n generalizing i a with
  | zero => omega
  | succ n ih =>
    rw [pack]
    cases i with
    | zero =>
      rw [inside _ _ _ _ (by cases a 0 <;> decide)]
      rw [(pack_closed p n _).1]
      cases a 0 <;> decide +kernel
    | succ i =>
      rw [show 31*(i+1)+30=(block (a 0)).length+(31*i+30) by
        rw [show (block (a 0)).length = 31 by cases a 0 <;> rfl];omega,outside]
      exact ih _ i (by omega)

def row (v : List Nat) : Tape := fun i => read (col v shifted (i%v.length)) (i/v.length)

theorem start (v : List Nat) (i t : Nat) (h : i < v.length) :
    row v (i+t*v.length) = read (col v shifted i) t := by
  have lt : 0 < v.length := by omega
  unfold row
  rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h,Nat.add_mul_div_right _ _ lt,
    Nat.div_eq_of_lt h,Nat.zero_add]

theorem phase {v : List Nat} (c : Closed v) (hk : 2 < v.length) (i t : Nat)
    (h : i < v.length+2) : row v (i+t*v.length) = read (col v shifted i) t := by
  by_cases p : i < v.length
  · exact start _ _ _ p
  have endcol (j : Nat) : col v shifted (v.length+j) = col [] shifted j := by
    simpa using outside v [] shifted j
  have eq := c.1
  unfold tip at eq
  have a := congrArg Prod.fst eq
  have b := congrArg Prod.snd eq
  dsimp only at a b
  have q (j : Nat) : v.length+j+t*v.length=j+(t+1)*v.length := by
    rw [Nat.succ_mul];omega
  rcases (show i=v.length+0 ∨ i=v.length+1 by omega) with rfl | rfl
  · rw [q,start _ _ _ (by omega),a,endcol]
    exact (phases t).1.symm
  · rw [q,start _ _ _ (by omega),b,endcol]
    exact (phases t).2.symm

theorem is_wave {v : List Nat} (c : Closed v) (hk : 2 < v.length) :
    Wave (row v) v.length := by
  intro j
  let i := j%v.length
  let t := j/v.length
  have lt : i < v.length := Nat.mod_lt _ (by omega)
  have eq : j=i+t*v.length := by
    unfold i t
    rw [Nat.mul_comm,Nat.mod_add_div]
  have h := c.2 ⟨i,lt⟩ ⟨t%15,Nat.mod_lt _ (by decide)⟩
  rw [eq,show i+t*v.length+v.length=i+(t+1)*v.length by rw [Nat.succ_mul];omega,
    show i+t*v.length+1=i+1+t*v.length by omega,show i+t*v.length+2=i+2+t*v.length by omega,
    phase c hk _ _ (by omega),phase c hk _ _ (by omega),phase c hk _ _ (by omega),
    phase c hk _ _ (by omega)]
  unfold read at *
  simpa only [Nat.mod_mod,Nat.mod_add_mod] using h

theorem cycle (v : List Nat) (hk : 2 < v.length) (i : Nat) :
    row v (i+15*v.length) = row v i := by
  unfold row read
  rw [Nat.add_mul_mod_self_right,Nat.add_mul_div_right _ _ (by omega),
    Nat.add_mod_right]

end Rule30.Transit.ShortOrbits
