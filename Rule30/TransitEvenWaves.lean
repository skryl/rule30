import Rule30.TransitEvenTiles

/-!
Two fragments can be placed next to each other by adding the
temporal offset of the first to the second. An offset of one
modulo 34 closes a travelling wave of even strided period.
-/
namespace Rule30.Transit.Even
open Arithmetic

namespace Patch
variable {n m d e : Nat}

def place (a : Patch n d) (b : Patch m e) (i t : Nat) : Bool :=
  if i < n then a.v i t else b.v (i-n) (t+d)

theorem left (a : Patch n d) (b : Patch m e) (i t : Nat) (h : i < n+2) :
    place a b i t = a.v i t := by
  unfold place
  split
  · rfl
  · rcases (show i=n ∨ i=n+1 by omega) with rfl|rfl
    · rw [Nat.sub_self,(b.start _).1,(a.stop _).1]
    · rw [Nat.add_sub_cancel_left,(b.start _).2,(a.stop _).2]

theorem right (a : Patch n d) (b : Patch m e) (i t : Nat) :
    place a b (n+i) t = b.v i (t+d) := by
  unfold place
  rw [if_neg (by omega),Nat.add_sub_cancel_left]

def join (a : Patch n d) (b : Patch m e) : Patch (n+m) (d+e) where
  v := place a b
  start t := by rw [left _ _ 0 _ (by omega),left _ _ 1 _ (by omega)];exact a.start _
  stop t := by
    rw [right,Nat.add_assoc n m 1,right,← Nat.add_assoc t d e]
    exact b.stop _
  law i t h := by
    by_cases lt : i < n
    · rw [left _ _ _ _ (by omega),left _ _ _ _ (by omega),left _ _ _ _ (by omega),
        left _ _ _ _ (by omega)]
      exact a.law _ _ lt
    · let j := i-n
      rw [show i=n+j by unfold j;omega,Nat.add_assoc n j 1,Nat.add_assoc n j 2,
        right,right,right,right,show t+1+d=t+d+1 by omega]
      exact b.law _ _ (by unfold j;omega)
  cycle i t := by
    unfold place
    split
    · exact a.cycle _ _
    rw [show t+34+d=t+d+34 by omega,b.cycle]

def empty : Patch 0 0 where
  v i t := read (if i=0 then root.1 else root.2) t
  start _ := ⟨rfl,rfl⟩
  stop _ := ⟨rfl,rfl⟩
  law _ _ lt := False.elim (Nat.not_lt_zero _ lt)
  cycle _ _ := by unfold read;rw [Nat.add_mod_right]

def pieces (a : Patch n d) : (j : Nat) → Patch (n*j) (d*j)
  | 0 => empty
  | j+1 => Nat.mul_succ n j ▸ Nat.mul_succ d j ▸ join (pieces a j) a

def row (a : Patch n d) : Tape := fun i => a.v (i%n) (i/n)

theorem start_row (a : Patch n d) (i t : Nat) (h : i < n) :
    row a (i+t*n) = a.v i t := by
  unfold row
  rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h,Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt h,Nat.zero_add]

theorem phase (a : Patch n d) (hk : 2 < n) (hd : d%34 = 1) (i t : Nat)
    (h : i < n+2) : row a (i+t*n) = a.v i t := by
  by_cases p : i < n
  · exact start_row _ _ _ p
  have fix (b : Nat) : read b (t+d) = read b (t+1) := by
    unfold read
    rw [Nat.add_mod t d,hd,Nat.mod_add_mod]
  have q (j : Nat) : n+j+t*n=j+(t+1)*n := by
    rw [Nat.succ_mul];omega
  rcases (show i=n+0 ∨ i=n+1 by omega) with e|e <;> rw [e]
  · rw [q,start_row _ _ _ (by omega),(a.start _).1];simp only [Nat.add_zero];rw [(a.stop _).1,fix]
  · rw [q,start_row _ _ _ (by omega),(a.start _).2,(a.stop _).2,fix]

theorem wave (a : Patch n d) (hk : 2 < n) (hd : d%34 = 1) :
    Wave a.row n := by
  intro j
  let i := j%n
  let t := j/n
  have lt : i < n := Nat.mod_lt _ (by omega)
  have eq : j=i+t*n := by unfold i t;rw [Nat.mul_comm,Nat.mod_add_div]
  rw [eq,show i+t*n+n=i+(t+1)*n by rw [Nat.succ_mul];omega,
    show i+t*n+1=i+1+t*n by omega,show i+t*n+2=i+2+t*n by omega,
    phase a hk hd _ _ (by omega),phase a hk hd _ _ (by omega),
    phase a hk hd _ _ (by omega),phase a hk hd _ _ (by omega)]
  exact a.law _ _ lt

theorem period (a : Patch n d) (hk : 2 < n) (i : Nat) :
    row a (i+34*n) = row a i := by
  unfold row
  rw [Nat.add_mul_mod_self_right,Nat.add_mul_div_right _ _ (by omega),a.cycle]

theorem even (a : Patch n d) (hk : 2 < n) (hd : d%34 = 1) (t : Nat) :
    ¬ Capacity.Matches n a.row (Capacity.rows a.row n (2*t+1)) := by
  intro hit
  let p := (2*t+1)*n
  have f := a.wave hk hd
  have same (i : Nat) : a.row i = a.row (i+p) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases h : i < n
      · exact hit i h
      let j := i-n
      rw [show i=j+n by unfold j;omega,show j+n+p=j+p+n by omega,f,f,
        show j+p+1=j+1+p by omega,show j+p+2=j+2+p by omega,ih j (by unfold j;omega),
        ih (j+1) (by unfold j;omega),ih (j+2) (by unfold j;omega)]
  have repeat_eq (j : Nat) : a.row 0 = a.row (0+j*p) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul,← Nat.add_assoc,← same,← ih]
  have eq := repeat_eq 17
  unfold p at eq
  rw [← Nat.mul_assoc,
    show a.row 0 = a.v 0 0 by simpa using a.start_row 0 0 (by omega),start_row _ _ _ (by omega),
    (a.start _).1,(a.start _).1] at eq
  unfold read at eq
  rw [show 17*(2*t+1)%34=17 by omega] at eq
  exact (by decide : root.1.testBit (0%34) ≠ root.1.testBit 17) eq

end Patch

theorem lengths {k : Nat} (h : 1632310 ≤ k) :
    ∃ u w, 159*u+302*w=k ∧ (5*u+21*w)%34=1 := by
  let w := (467*k+4611)%5406
  have b : w < 5406 := Nat.mod_lt _ (by decide)
  have e : 467*k+4611=w+5406*((467*k+4611)/5406) := (Nat.mod_add_div _ _).symm
  exact ⟨(k-302*w)/159,w,by omega,by omega⟩

/-- At every sufficiently large order there is a seed with an even
strided period. The period divides 34. -/
theorem all_large {k : Nat} (h : 1632310 ≤ k) :
    ∃ v, Wave v k ∧ (∀ i, v (i+34*k) = v i) ∧
      ∀ t, ¬ Capacity.Matches k v (Capacity.rows v k (2*t+1)) := by
  obtain ⟨u,w,rfl,hd⟩ := lengths h
  let a := (shortPatch.pieces u).join (longPatch.pieces w)
  exact ⟨a.row,a.wave (by omega) hd,a.period (by omega),a.even (by omega) hd⟩

end Rule30.Transit.Even
