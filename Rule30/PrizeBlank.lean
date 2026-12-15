import Rule30.CenterEdge

/-!
A blank word has a much smaller tree of periodic preimages than
arbitrary periodic words. The two right inputs of a block give four
scanner states. Each edge in the tree is checked by inverting a block.
We discard two copies to settle the scanner and one to align rotations.
-/
namespace Rule30.Center.Blank
open Reverse

private def states := [0,1,2,3]

private def action (p v s : Nat) := invert v s p % 4

private def shift (p w r : Nat) := ((w + 2^p * w) >>> r) % 2^p

private def minimal (p w : Nat) : Nat → Nat
  | 0 => shift p w 0
  | n+1 => min (shift p w (n+1)) (minimal p w n)

private def unique : List Nat → List Nat
  | [] => []
  | w::ws => if w ∈ ws then unique ws else w :: unique ws

private theorem retain {w : Nat} {ws : List Nat} (h : w ∈ ws) : w ∈ unique ws := by
  induction ws with
  | nil => contradiction
  | cons u us ih =>
    rw [unique]
    split
    · rename_i mem
      apply ih
      rcases List.mem_cons.mp h with rfl|ok
      · exact mem
      · exact ok
    · rw [List.mem_cons]
      exact (List.mem_cons.mp h).imp_right ih

private def parents (p v : Nat) : List Nat :=
  unique (states.filterMap fun e =>
    let z := invert v e p
    if z%4=e ∧ z%2^p ≠ 0 then some (minimal p (z%2^p) (p-1)) else none)

private def stable (p v : Nat) := states.all fun e =>
  let d := action p v (action p v e)
  action p v d == d

private def check (p : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | t+1, v => stable p v && (parents p v).all (check p t)


variable {x : Row} {a b c : Int} {p v t : Nat}

/-- One complete period with a specified orientation at the high end.
The endpoint may extend beyond the interval we want to recover. -/
private def Tile (x : Row) (a b : Int) (p v : Nat) :=
  ∃ c ≥ b, Spatial x a c p ∧ word x c p = v

private theorem minimal_ok (p w n : Nat) :
    ∃ r ≤ n, minimal p w n = shift p w r := by
  induction n with
  | zero => exact ⟨0,by decide,rfl⟩
  | succ n ih =>
    obtain ⟨r,le,h⟩ := ih
    rw [minimal, Nat.min_def]
    split
    · exact ⟨_, Nat.le_refl _, rfl⟩
    exact ⟨r,by omega,h⟩

private theorem append (x : Row) (i : Int) (m n : Nat) :
    word x i (m+n) = word x i m + 2^m * word x (i+m) n := by
  induction m generalizing i with
  | zero => simp [word]
  | succ m ih =>
    rw [Nat.succ_add,word, ih, Nat.mul_add, word,Nat.pow_succ',
        Nat.mul_assoc (2:Nat) (2^m),show i+1+m=i+↑(m+1) by omega]
    omega

private theorem left (x : Row) (i : Int) (m n : Nat) :
    word x i (m+n) % 2^m = word x i m := by
  rw [append, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (short ..)]

private theorem move (per : Spatial x a c p) (lo : a ≤ b) (hi : b+p ≤ c+1) :
    word x b p = word x (b+p) p := by
  apply words_equal
  intro j lt
  rw [per (b+j) (by omega) (by omega),show b+↑j+↑p=b+↑p+↑j by omega]

private theorem rotated (pos : 0 < p) (ab : a ≤ b) (bc : b+p ≤ c)
    (per : Spatial x a c p) (data : word x c p = v) :
    Tile x a b p (minimal p v (p-1)) := by
  obtain ⟨r,le,e⟩ := minimal_ok p v (p-1)
  let j := c-↑p
  have sum : word x j (p+p) = v + 2^p*v := by
    rw [append,move (b:=j) per (by unfold j;omega) (by unfold j;omega),
      show j+p=c by unfold j;omega,data]
  refine ⟨j+r,by unfold j;omega,
    fun i l u => per i l (by unfold j at u; omega), ?_⟩
  rw [e,shift,← sum]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases lt : k < p
  · rw [decide_eq_true lt,Bool.true_and,word_bit x _ lt,word_bit x j (by omega)]
    congr 1
    omega
  rw [decide_eq_false lt,Bool.false_and,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (short ..) (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem back (per : Spatial (step x) (a+1) (c+1+2*↑p) p) (ac : a ≤ c)
    (sync : word x c 2 = word x (c+p) 2) : Spatial x a c p := by
  have h₀ := congrArg (fun u => Nat.testBit u 0) sync
  have h₁ := congrArg (fun u => Nat.testBit u 1) sync
  simp only [word_bit _ _ (by decide : 0 < 2), Int.natCast_zero, Int.add_zero] at h₀
  simp only [word_bit _ _ (by decide : 1 < 2), Int.natCast_one] at h₁
  have go (n : Nat) (stop : a ≤ c-n) :
      x (c-n) = x (c-n+p) ∧ x (c-n+1) = x (c-n+p+1) := by
    induction n with
    | zero => simpa using And.intro h₀ h₁
    | succ n ih =>
      obtain ⟨here,next⟩ := ih (by omega)
      have eq := per (c-n) (by omega) (by omega)
      rw [step,step,localRule,localRule,here,next,Bool.xor_left_inj] at eq
      rw [show c-↑(n+1)=c-↑n-1 by omega,
          show c-↑n-1+↑p = c-↑n+↑p-1 by omega,
          Int.sub_add_cancel,show c-↑n+↑p-1+1=c-↑n+↑p by omega]
      exact ⟨eq,here⟩
  intro j hj hk
  have h := go (c-j).toNat (by omega)
  rw [show c-↑(c-j).toNat = j by omega] at h
  exact h.1

private theorem read (x : Row) (c : Int) (p : Nat) (h : word (step x) (c+1) p = v) :
    action p v (word x (c+p) 2) = word x c 2 := by
  rw [action,← h,invert_ok,Nat.add_comm p 2]
  exact left _ _ 2 p

private theorem state (x : Row) (c : Int) : word x c 2 ∈ states := by
  have h := short x c 2
  simp only [states,List.mem_cons,List.not_mem_nil,or_false]
  omega

private theorem predecessor (pos : 0 < p) (ab : a ≤ b)
    (ready : stable p v = true)
    (tile : Tile (step x) (a+1) (b+1+3*↑p) p v) :
    ∃ w, (w = 0 ∨ w ∈ parents p v) ∧ Tile x a b p w := by
  obtain ⟨d,dd,per,data⟩ := tile
  let j := d-1-2*↑p
  have top : j+1+2*↑p = d := by unfold j;omega
  have space : b+p ≤ j := by unfold j;omega
  have m₂ : word (step x) (j+p+p+1) p = v := by
    rw [show j+p+p+1=d by omega,data]
  have m₁ : word (step x) (j+p+1) p = v := by
    rw [move (c:=d) per (by omega) (by omega),show j+p+1+p=j+p+p+1 by omega,m₂]
  have m₀ : word (step x) (j+1) p = v := by
    rw [move (c:=d) per (by omega) (by omega),show j+1+p=j+p+1 by omega,m₁]
  have fixed := List.all_eq_true.mp ready (word x (j+p+p+p) 2) (state ..)
  simp only [beq_iff_eq,read x _ _ m₂,read x _ _ m₁] at fixed
  let e := word x (j+p) 2
  have hold : invert v e p % 4 = e := fixed
  have per' : Spatial x a j p := by
    apply back (by rwa [top]) (by omega)
    rw [← read x _ _ m₀]
    exact fixed
  let u := invert v e p % 2^p
  have val : word x j p = u := by
    unfold u e
    rw [← m₀,invert_ok,left]
  by_cases zero : u = 0
  · exact ⟨0,.inl rfl,j,by omega,per',val.trans zero⟩
  refine ⟨_,.inr (retain ?_),rotated pos ab space per' val⟩
  apply List.mem_filterMap.mpr
  refine ⟨e,state ..,?_⟩
  exact if_pos (And.intro hold zero)

private theorem shorter (yes : check p (t+1) v = true) : check p t v = true := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    rw [check,Bool.and_eq_true,List.all_eq_true] at yes
    rw [check,Bool.and_eq_true,List.all_eq_true]
    exact ⟨yes.1, fun w h => ih (yes.2 w h)⟩

private theorem truncate {n : Nat} (yes : check p n v = true) (le : t ≤ n) :
    check p t v = true := by
  induction le with
  | refl => exact yes
  | step _ ih => exact ih (shorter yes)

private theorem recover (pos : 0 < p) (ab : a ≤ b)
    (blank : check p t 0 = true) (ok : check p t v = true)
    (tile : Tile (run x t) (a+t) (b+t+3*↑(p*t)) p v) : Spatial x a b p := by
  induction t generalizing v with
  | zero =>
    obtain ⟨c,h,per,_⟩ := tile
    intro j l r
    exact per j (by omega) (by simp at h;omega)
  | succ t ih =>
    rw [check,Bool.and_eq_true,List.all_eq_true] at ok
    rw [run,Nat.mul_succ,show a+↑(t+1)=a+t+1 by omega,
        show b+↑(t+1)+3*↑(p*t+p)=b+↑t+3*↑(p*t)+1+3*↑p by omega] at tile
    obtain ⟨w,mem,h⟩ := predecessor (b:=b+t+3*↑(p*t)) pos (by omega) ok.1 tile
    apply ih (shorter blank) _ h
    rcases mem with rfl|mem
    · exact shorter blank
    exact ok.2 _ mem

private theorem clear (pos : 0 < p) (yes : check p t 0 = true)
    (off : ∀ j, a+t ≤ j → j ≤ b+t+3*↑(p*t)+p → run x t j = false) :
    Spatial x a b p := by
  by_cases good : a ≤ b
  · apply recover (v:=0) pos good yes yes
    let c := b+↑t+3*↑(p*t)
    refine ⟨c,Int.le_refl _,fun j l h => ?_,?_⟩
    · rw [off _ l (by unfold c at h;omega),off _ (by omega) (by unfold c at h;omega)]
    · apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.zero_testBit]
      by_cases lt : k < p
      · rw [word_bit _ _ lt]
        apply off <;> unfold c <;> omega
      exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (short ..) (Nat.pow_le_pow_right (by decide) (by omega)))
  exact fun j l r => False.elim (good (Int.le_trans l r))


set_option maxRecDepth 12000
set_option maxHeartbeats 80000000

private theorem check17 : check 12 17 0 = true := by decide +kernel
private theorem check65 : check 24 65 0 = true := by decide +kernel

/-- A blank interval at any of the first 17 ticks forces period 12
on an interval of the original row. The rest of the row is arbitrary. -/
theorem twelve (early : t ≤ 17)
    (off : ∀ j, a+t ≤ j → j ≤ b+t+36*↑t+12 → run x t j = false) :
    Spatial x a b 12 := by
  apply clear (by decide) (truncate check17 early)
  intros j lo hi
  exact off j lo (by omega)

/-- Through 65 ticks the period need only be 24. -/
theorem twenty_four (early : t ≤ 65)
    (off : ∀ j, a+t ≤ j → j ≤ b+t+72*↑t+24 → run x t j = false) :
    Spatial x a b 24 := by
  apply clear (by decide) (truncate check65 early)
  intros j lo hi
  exact off j lo (by omega)

end Rule30.Center.Blank
