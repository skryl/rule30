import Rule30.LookupData

/-!
The first 401 columns reach sixteen different phases from sixteen raw
patches. Each following column locks to its phase within another period.
All coordinates are measured from the left edge of the expanding patch.
-/
namespace Rule30.Lookup
open Carrier Plan.Packed

/-- Four arbitrary bits, from low to high significance, are stored at raw
physical sites 3, 4, 9, 14. All other initial sites are fixed. -/
def data (u : Fin 16) : Nat := 44227 |||
  ((u.val &&& 1) <<< 3) ||| ((u.val &&& 2) <<< 3) |||
  ((u.val &&& 4) <<< 7) ||| ((u.val &&& 8) <<< 11)

def row (r : Nat) : Row := fun i => if i < 0 then false else r.testBit i.toNat

def initial (u : Fin 16) := row (data u)

theorem physical (u : Fin 16) (i : Int) :
    initial u i = if i = 3 then u.val.testBit 0 else if i = 4 then u.val.testBit 1 else
      if i = 9 then u.val.testBit 2 else if i = 14 then u.val.testBit 3 else row 44227 i := by
  by_cases hi : i < 0
  · simp [initial,row,hi,show i ≠ 3 by omega,show i ≠ 4 by omega,
      show i ≠ 9 by omega,show i ≠ 14 by omega]
  by_cases lt : i < 16
  · have table (v j : Fin 16) :
        initial v j.val = if (j.val:Int) = 3 then v.val.testBit 0 else
        if (j.val:Int) = 4 then v.val.testBit 1 else if (j.val:Int) = 9 then v.val.testBit 2
        else if (j.val:Int) = 14 then v.val.testBit 3 else row 44227 j.val := by
      decide +revert +kernel
    simpa [Int.toNat_of_nonneg (by omega : 0 ≤ i)] using table u ⟨i.toNat,by omega⟩
  have small (v : Fin 16) : data v < 2^16 := by decide +revert
  have big : 2^16 ≤ 2^i.toNat := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [initial,row,if_neg hi,if_neg (by omega : i ≠ 3),if_neg (by omega : i ≠ 4),
    if_neg (by omega : i ≠ 9),if_neg (by omega : i ≠ 14)]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small u) big),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 44227 < 2^16) big)]

def update (r : Nat) := (r <<< 2) ^^^ ((r <<< 1) ||| r)

private theorem shift (r d : Nat) (i : Int) :
    row (r <<< d) i = row r (i-d) := by
  unfold row
  by_cases neg : i < 0
  · rw [if_pos neg,if_pos (by omega)]
  rw [if_neg neg,Nat.testBit_shiftLeft]
  by_cases small : i-(d:Int) < 0
  · simp [small,show ¬ (i.toNat ≥ d) by omega]
  rw [if_neg small,decide_eq_true (by omega),Bool.true_and,show i.toNat-d = (i-d).toNat by omega]

private theorem edge (r : Nat) : ray (row r) 1 = row (update r) := by
  funext i
  rw [advance]
  have init (x : Row) : ray x 0 = x := by funext j; simp [ray,run]
  rw [init,localRule,show i-2 = i-↑(2:Nat) by rfl,show i-1 = i-↑(1:Nat) by rfl,← shift r 2,← shift r 1]
  by_cases lo : i < 0
  · simp [row,lo]
  simp [row,lo,update,Nat.testBit_xor,Nat.testBit_or]

def iter (r : Nat) : Nat → Nat
  | 0 => r
  | t+1 => iter (update r) t

theorem packed (r t : Nat) : ray (row r) t = row (iter r t) := by
  induction t generalizing r with
  | zero => funext j; simp [ray,run,iter]
  | succ t ih =>
    rw [iter,show t+1 = 1+t by omega,add,edge,ih]

def ideal (t : Nat) : Row := row (line (t%16))

private theorem clipped {a b n : Nat} (h : a &&& ones n = b &&& ones n) :
    Agree ((n:Int)-1) (row a) (row b) := by
  intro j hj
  by_cases lo : j < 0
  · simp [row,lo]
  have eq := congrArg (fun r => Nat.testBit r j.toNat) h
  simpa [row,lo,Nat.testBit_and,show j.toNat < n by omega] using eq

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
/-- At tick 520, all sixteen inputs have reached distinct phases on
the first 401 cells. -/
theorem synchronize (u : Fin 16) :
    Agree 400 (ray (initial u) 520) (ideal (phase u.val)) := by
  have table (v : Fin 16) :
      iter (data v) 520 &&& ones 401 = line (phase v.val % 16) &&& ones 401 := by
    decide +revert +kernel
  rw [initial,packed]
  exact clipped (table u)

theorem cycle (t : Nat) :
    Agree ((W:Int)-1) (ray (ideal t) 1) (ideal (t+1)) := by
  have table (p : Fin 16) : update (line p.val) &&& ones W =
      line ((p.val+1)%16) &&& ones W := by decide +revert +kernel
  rw [ideal,ideal,edge]
  have h := clipped (table ⟨t%16,by omega⟩)
  simp only [Nat.mod_add_mod] at h
  exact h

theorem repeated (s t : Nat) :
    Agree ((W:Int)-1) (ray (ideal s) t) (ideal (s+t)) := by
  induction t with
  | zero => intro j _; simp [ray,run]
  | succ t ih =>
    rw [← Nat.add_assoc s,add]
    intro j hj
    exact (ih.after 1 j hj).trans (cycle (s+t) j hj)

private def union : Nat → Nat
  | 0 => ones 400
  | n+1 => union n ||| line n

/-- Each guard in the long extension goes high during every 16 ticks.
One such tick erases all dependence on the old bit to its right. -/
private theorem guard (s j : Nat) (lo : 400 ≤ j) (hi : j < W) :
    ∃ r : Nat, r < 16 ∧ ideal (s+r) j = true := by
  have witness (n : Nat) (h : (union n).testBit j = true) :
      ∃ k, k < n ∧ (line k).testBit j = true := by
    induction n with
    | zero => simp [union, show ¬ j < 400 by omega] at h
    | succ n ih =>
      rw [union,Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with a|b
      · obtain ⟨k,hk,y⟩ := ih a
        exact ⟨k,by omega,y⟩
      exact ⟨n,by omega,b⟩
  have table : union 16 = ones W := by decide +kernel
  obtain ⟨k,hk,y⟩ := witness 16 (by simp [table,hi])
  let r := (16 + k - s%16)%16
  have eq : (s+r)%16 = k := by unfold r; omega
  exact ⟨r,by unfold r; omega,by simp [ideal,row,eq,y]⟩

private theorem extend {x y : Row} {j : Int} (a : Agree j x y) (b : x j = true) :
    Agree (j+1) (ray x 1) (ray y 1) := by
  intro i hi
  by_cases left : i ≤ j
  · exact a.after 1 i left
  rw [show i = j+1 by omega,advance,advance,
    show j+1-1 = j by omega,show j+1-2 = j-1 by omega]
  have init (z : Row) : ray z 0 = z := by funext k; simp [ray,run]
  rw [init,init,localRule,localRule,← a j (by omega),a (j-1) (by omega),b]
  simp

private theorem align (u : Fin 16) (s t j : Nat) (hj : j < W)
    (h : Agree j (ray (initial u) (520+s)) (ideal (phase u.val+s))) :
    Agree j (ray (initial u) (520+(s+t))) (ideal (phase u.val+(s+t))) := by
  rw [← Nat.add_assoc,← Nat.add_assoc,add]
  intro i hi
  exact (h.after t i hi).trans (repeated _ _ i (by omega))

theorem settle (u : Fin 16) (n : Nat) (hn : 400+n < W) :
    Agree (↑(400+n:Nat)) (ray (initial u) (520+16*n)) (ideal (phase u.val+16*n)) := by
  induction n with
  | zero => exact synchronize u
  | succ n ih =>
    let j := 400+n
    let s := 16*n
    have room : j+1 < W := by unfold j; omega
    obtain ⟨r,lt,on⟩ := guard (phase u.val+s) j (by unfold j; omega) (by omega)
    have mid := align u s r j (by omega) (ih (by omega))
    rw [Nat.add_assoc] at on
    have x : ray (initial u) (520+(s+r)) j = true := (mid _ (by omega)).trans on
    have next := extend mid x
    have matched : Agree (↑(j+1:Nat))
        (ray (initial u) (520+(s+r+1))) (ideal (phase u.val+(s+r+1))) := by
      rw [← Nat.add_assoc 520,← Nat.add_assoc (phase u.val), add]
      intro i hi
      exact (next i (by omega)).trans (cycle _ i (by omega))
    have h := align u (s+r+1) (15-r) (j+1) room matched
    rw [show s+r+1+(15-r) = 16*(n+1) by unfold s; omega] at h
    exact h

theorem aligned (u : Fin 16) (t : Nat) (late : 520+16*(W-401) ≤ t)
    (j : Nat) (bound : j < W) :
    run (initial u) t (j-t:Int) = (line ((phase u.val+t-520)%16)).testBit j := by
  let d := t-(520+16*(W-401))
  have eq := align u (16*(W-401)) d (400+(W-401)) (by decide)
    (settle u (W-401) (by decide)) (j:Int) (by unfold W at *;omega)
  rw [show 520+(16*(W-401)+d) = t by unfold d;omega,
      show phase u.val+(16*(W-401)+d) = phase u.val+t-520 by unfold d;omega] at eq
  simpa [ray,ideal,row] using eq

end Rule30.Lookup
