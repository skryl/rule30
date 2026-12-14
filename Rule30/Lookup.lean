import Rule30.LookupCover
import Rule30.LookupRun

/-!
Every Boolean formula on four independently writable physical sites
appears at a selected location and phase in a periodic strip. The same
four-input patch works for all functions. Readout choices vary.
-/
namespace Rule30.Lookup
open Plan.Packed

private theorem trace_bit (j n i : Nat) :
    (trace j n).testBit i = (decide (i < n) && (line i).testBit j) := by
  induction n with
  | zero => simp [trace]
  | succ n ih =>
    rw [trace,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_shiftRight,
      show (1:Nat) = 2^0 by decide,Nat.testBit_two_pow,ih]
    by_cases same : i = n
    · subst i
      simp
    by_cases small : i < n
    · simp [small, show i < n+1 by omega, show ¬ i ≥ n by omega]
    simp [small, show ¬ i < n+1 by omega, show ¬ 0 = i-n by omega]

private theorem rotate_bit (j d i : Nat) (hd : d < 16) (hi : i < 16) :
    (rotate (trace j 16) d).testBit i = (line ((d+i)%16)).testBit j := by
  rw [rotate,Nat.testBit_and,show (65535:Nat) = ones 16 by decide,ones_bit,
      Nat.testBit_shiftRight,Nat.testBit_or,Nat.testBit_shiftLeft,trace_bit,trace_bit]
  by_cases small : d+i < 16
  · simp [hi,small,show ¬d+i ≥ 16 by omega,Nat.mod_eq_of_lt small]
  simp [hi,small,show d+i ≥ 16 by omega,show d+i-16 < 16 by omega,
    show (d+i)%16 = d+i-16 by omega]

def Hit (f : Nat) := ∃ j d : Nat, d < 16 ∧ rotate (trace j 16) d = f

private theorem in_ring {f j n : Nat} (hn : n ≤ 16)
    (h : (ring (trace j 16) n).testBit f = true) : Hit f := by
  induction n with
  | zero => simp [ring] at h
  | succ n ih =>
    rw [ring,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,
      decide_eq_true_eq] at h
    rcases h with e|e
    · exact ih (by omega) e
    exact ⟨j,n,by omega,e⟩

private theorem in_cover {f a n : Nat} (h : (cover a n).testBit f = true) : Hit f := by
  induction n generalizing a with
  | zero => exact in_ring (j:=atIndex a) (n:=16) (by omega) h
  | succ n ih =>
    rw [cover,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with e|e <;> exact ih e

private theorem split_set (a b c d e f g h i q : Nat)
    (y : (a ||| b ||| c ||| d ||| e ||| f ||| g ||| h ||| i).testBit q = true)
    (ya : a.testBit q = true → Hit q) (yb : b.testBit q = true → Hit q)
    (yc : c.testBit q = true → Hit q) (yd : d.testBit q = true → Hit q)
    (ye : e.testBit q = true → Hit q) (yf : f.testBit q = true → Hit q)
    (yg : g.testBit q = true → Hit q) (yh : h.testBit q = true → Hit q)
    (yi : i.testBit q = true → Hit q) : Hit q := by
  simp only [Nat.testBit_or,Bool.or_eq_true] at y
  rcases y with (((((((z|z)|z)|z)|z)|z)|z)|z)|z
  · exact ya z
  · exact yb z
  · exact yc z
  · exact yd z
  · exact ye z
  · exact yf z
  · exact yg z
  · exact yh z
  · exact yi z

private theorem has (s : Nat) (h : s = ones 65536) (f : Nat) (hf : f < 65536) :
    s.testBit f = true := by rw [h,ones_bit];exact decide_eq_true hf

private theorem by_group {a b : Nat} (eq : cover a 9 = b) {f : Nat}
    (h : b.testBit f = true) : Hit f := by
  rw [← eq] at h
  exact in_cover h

theorem covered (f : Nat) (hf : f < 65536) : Hit f :=
  split_set group0 group1 group2 group3 group4 group5 group6 group7 (cover 4096 5)
    f (has _ all f hf) (by_group block0) (by_group block1) (by_group block2)
    (by_group block3) (by_group block4) (by_group block5) (by_group block6)
    (by_group block7) in_cover

theorem truth_table (f : Fin 16 → Bool) :
    ∃ j d : Nat, j < W ∧ d < 16 ∧
      ∀ u : Fin 16, (line ((d+phase u.val)%16)).testBit j = f u := by
  let g (v : Nat) := f ⟨phase v % 16,by omega⟩
  obtain ⟨j,d,hd,eq⟩ := covered (pack g 16) (pack_lt g 16)
  have table (u : Fin 16) : phase u.val < 16 ∧ phase (phase u.val) % 16 = u.val := by
    decide +revert
  have result (u : Fin 16) : (line ((d+phase u.val)%16)).testBit j = f u := by
    obtain ⟨lo,inv⟩ := table u
    rw [← rotate_bit j d _ hd lo,eq,pack_bit]
    simp [g,lo,inv]
  by_cases room : j < W
  · exact ⟨j,d,room,hd,result⟩
  refine ⟨2,d,by decide,hd,?_⟩
  have short (s : Fin 16) : line s.val < 2^W ∧ (line s.val).testBit 2 = false := by
    decide +revert +kernel
  intro u
  have v := short ⟨(d+phase u.val)%16,by omega⟩
  rw [← result u,v.2,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le v.1 (Nat.pow_le_pow_right (by decide) (by omega : W ≤ j)))]

def start : Nat := 520 + 16*(W-401)

/-- For any Boolean function of four independent raw input bits there
is a fixed tap and a phase, independent of the input. That physical
site in the left-moving frame gives the answer every 16 ticks forever. -/
theorem lookup (f : Fin 16 → Bool) :
    ∃ j d : Nat, j < W ∧ d < 16 ∧ ∀ u : Fin 16, ∀ n : Nat,
      let t := start+d+16*n
      run (initial u) t (j-t:Int) = f u := by
  obtain ⟨j,d,hj,hd,h⟩ := truth_table f
  refine ⟨j,d,hj,hd,?_⟩
  intro u n
  dsimp only
  rw [aligned u _ (by unfold start; omega) j hj,
    show (phase u.val+(start+d+16*n)-520)%16 = (d+phase u.val)%16 by
      unfold start; omega]
  exact h u

private theorem move (x : Row) (c i : Int) (t : Nat) :
    run (fun s => x (s-c)) t i = run x t (i-c) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [run,step,ih]
    congr 2 <;> omega

/-- Move the sixteen-cell seed by a constant depending on the desired
function. A fixed detector at site 0 then reads the answer at a prescribed
time, independent of the four input bits. -/
theorem stationary (f : Fin 16 → Bool) :
    ∃ shift : Int, ∃ t : Nat, start ≤ t ∧ t < start + 16 ∧
      ∀ u : Fin 16, run (fun i => initial u (i-shift)) t 0 = f u := by
  obtain ⟨j,d,_,hd,h⟩ := lookup f
  refine ⟨↑(start+d:Nat)-(j:Int),start+d,by omega,by omega,?_⟩
  intro u
  rw [move,show (0:Int) - (↑(start+d:Nat)-(j:Int)) = j-↑(start+d:Nat) by
      omega]
  simpa using h u 0

end Rule30.Lookup
