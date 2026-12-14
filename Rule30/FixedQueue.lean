import Rule30.Basic

/-!
Finite, fixed-site NAND queue experiments. An unmodified orbit reads from
the same physical cells at every checkpoint. Diagnostic copies can flip one
written cell, one reread cell, or both. These checks cover a finite horizon.
-/
namespace Rule30.FixedQueue

/-- Site -d holds the low bit, and both exteriors are zero. -/
def unpack (d x : Nat) : Row := fun i =>
  if 0 ≤ i+d then x.testBit (i+d).toNat else false

def tick (x : Nat) := (x <<< 2) ^^^ ((x <<< 1) ||| x)

theorem unpack_tick (d x : Nat) : unpack (d+1) (tick x) = step (unpack d x) := by
  funext i
  simp only [unpack, tick, step, localRule, Nat.testBit_xor, Nat.testBit_or,
    Nat.testBit_shiftLeft, Int.natCast_succ]
  by_cases neg : i+(d+1: Int) < 0
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rfl
  rw [if_pos (by omega), if_pos (show 0 ≤ i+1+(d:Int) by omega)]
  rw [show (i+(d+1:Int)).toNat = (i+1+(d:Int)).toNat by omega]
  by_cases h : 0 ≤ i-1+(d:Int)
  · simp only [if_pos h, if_pos (show 0 ≤ i+(d:Int) by omega),
      decide_eq_true (show 2 ≤ (i+1+(d:Int)).toNat by omega),
      decide_eq_true (show 1 ≤ (i+1+(d:Int)).toNat by omega), Bool.true_and,
      show (i+1+(d:Int)).toNat-2 = (i-1+d).toNat by omega,
      show (i+1+(d:Int)).toNat-1 = (i+d).toNat by omega]
  rw [if_neg h]
  have small : (i+1+(d:Int)).toNat < 2 := by omega
  by_cases h' : 0 ≤ i+(d:Int)
  · simp [h', show (i+1+(d:Int)).toNat = 1 by omega, show (i+(d:Int)).toNat = 0 by omega]
  · simp [h', show (i+1+(d:Int)).toNat = 0 by omega]

def advance (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => advance (tick x) t

theorem unpack_advance (d x t : Nat) :
    unpack (d+t) (advance x t) = run (unpack d x) t := by
  induction t generalizing d x with
  | zero => rfl
  | succ t ih =>
    rw [advance, show d+(t+1) = d+1+t by omega, ih, unpack_tick,
      show t+1 = 1+t by omega, run_add]
    rfl

def flip (x : Row) (j : Nat) : Row := fun i => if i = j then !(x i) else x i

theorem unpack_flip (d x j : Nat) :
    unpack d (x ^^^ (1 <<< (d+j))) = flip (unpack d x) j := by
  funext i
  simp only [unpack, flip, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
  split <;> split <;> try omega
  · subst i
    simp [show ((j:Int)+d).toNat = d+j by omega]
  · simp [show d+j ≠ (i+(d:Int)).toNat by omega]
  · rfl

structure Layout where
  n : Nat
  gap : Nat
  stride : Nat
  steps : Nat
  base : Nat
  separation : Nat := 0

def taps (p : Layout) := (List.range (p.n+1)).map fun i => p.gap*i

def placed (d s : Nat) (coords : List Nat) : Nat :=
  ((coords.zipIdx).foldl (fun x ji =>
    if s.testBit ji.2 then x ||| (1 <<< (d+ji.1)) else x) 0)

def offset (p : Layout) := p.stride*p.steps

/-- Optional input copies sit one cell to the right of the second probes. -/
def copies (p : Layout) : List Nat :=
  if p.separation = 0 then [] else (taps p).map (· + p.separation + 1)

def patch (p : Layout) (s : Nat) :=
  p.base ||| placed (offset p) s (taps p) ||| placed (offset p) s (copies p)

def seed (p : Layout) (s : Nat) := unpack (offset p) (patch p s)

def sample (p : Layout) (x : Row) :=
  (taps p).map fun i : Nat =>
    if p.separation = 0 then x i else x i ^^ x (i + p.separation : Nat)

def readNat (p : Layout) (d x : Nat) :=
  (taps p).map fun i =>
    if p.separation = 0 then x.testBit (d+i)
    else x.testBit (d+i) ^^ x.testBit (d+(i+p.separation))

theorem sample_unpack (p : Layout) (d x : Nat) :
    sample p (unpack d x) = readNat p d x := by
  unfold sample readNat
  apply List.map_congr_left
  intro i _
  simp only [unpack, if_pos (show 0 ≤ (i : Int)+d by omega),
    if_pos (show 0 ≤ (↑(i+p.separation) : Int)+d by omega),
    show (↑i + (d:Int)).toNat = d+i by omega,
    show (↑(i+p.separation) + (d:Int)).toNat = d+(i+p.separation) by omega]

/-- Each test input uses the same template with only the initial data
sites filled. This lemma also applies at positions between the probes. -/
theorem away (p : Layout) (x y : Nat) (i : Int)
    (outside : ∀ j ∈ taps p ++ copies p, i ≠ (j : Int)) : seed p x i = seed p y i := by
  have missing (s : Nat) (js : List (Nat × Nat))
      (h : ∀ e ∈ js, i ≠ (e.1 : Int)) (z : Nat) (hi : 0 ≤ i+(offset p:Int)) :
      (js.foldl (fun x e =>
        if s.testBit e.2 then x ||| (1 <<< (offset p+e.1)) else x) z).testBit
          (i+offset p).toNat = z.testBit (i+offset p).toNat := by
    induction js generalizing z with
    | nil => rfl
    | cons a js ih =>
      rw [List.foldl_cons, ih (fun e he => h e (List.mem_cons_of_mem a he))]
      have ne := h a (by simp)
      have diff : (i+(offset p:Int)).toNat ≠ offset p+a.1 := by omega
      split <;> simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, diff.symm]
  have absent (l : List Nat) (sub : ∀ j ∈ l, j ∈ taps p ++ copies p) :
      ∀ e ∈ l.zipIdx, i ≠ (e.1 : Int) := by
    intro e he
    apply outside
    apply sub
    have H := List.mem_map_of_mem (f := Prod.fst) he
    simpa using H
  have h := absent (taps p) (by simp_all)
  have c := absent (copies p) (by simp_all)
  simp only [seed, unpack, patch, placed, Nat.testBit_or]
  split
  · rename_i hi
    rw [missing x _ h _ hi, missing y _ h _ hi, missing x _ c _ hi, missing y _ c _ hi]
  · rfl

/-- The register is the low bit. Bits 1 through n form the queue in order. -/
def update (p : Layout) (s : Nat) :=
  (s >>> 1) ||| (if (s &&& 3) = 3 then 0 else (1 <<< p.n))

/-- flags 1 and 2 select the first write and its later read, respectively. -/
def change (p : Layout) (flags k : Nat) : Option Nat :=
  if k = 1 ∧ flags.testBit 0 then some p.n
  else if k = p.n ∧ flags.testBit 1 then some 1
  else none

def observe (p : Layout) (flags k : Nat) (x : Row) : Nat → List (List Bool)
  | 0 => [sample p x]
  | m+1 =>
    let y := match change p flags k with
      | none => x
      | some j => flip x (p.gap*j)
    sample p x :: observe p flags (k+1) (run y p.stride) m

def record (p : Layout) (flags k d x : Nat) : Nat → List (List Bool)
  | 0 => [readNat p d x]
  | m+1 =>
    let y := match change p flags k with
      | none => x
      | some j => x ^^^ (1 <<< (d+p.gap*j))
    readNat p d x :: record p flags (k+1) (d+p.stride) (advance y p.stride) m

theorem exact_record (p : Layout) (flags k d x m : Nat) :
    record p flags k d x m = observe p flags k (unpack d x) m := by
  induction m generalizing k d x with
  | zero => simp only [record, observe, sample_unpack]
  | succ m ih =>
    rw [record, observe]
    simp only [sample_unpack, ih, unpack_advance]
    cases change p flags k <;> simp [unpack_flip]

theorem uninterrupted (p : Layout) (k : Nat) (x : Row) (m i : Nat) (hi : i ≤ m) :
    (observe p 0 k x m)[i]? = some (sample p (run x (p.stride*i))) := by
  induction m generalizing k x i with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [observe, run]
  | succ m ih =>
    cases i with
    | zero => simp [observe, run]
    | succ i =>
      have quiet : change p 0 k = none := by simp [change]
      simp only [observe, quiet, List.getElem?_cons_succ]
      rw [ih _ _ _ (by omega), ← run_add, Nat.mul_succ, Nat.add_comm]

def reference (p : Layout) (flags k s : Nat) : Nat → List (List Bool)
  | 0 => [(List.range (p.n+1)).map s.testBit]
  | m+1 =>
    let y := match change p flags k with
      | none => s
      | some j => s ^^^ (1 <<< j)
    (List.range (p.n+1)).map s.testBit :: reference p flags (k+1) (update p y) m

def Valid (p : Layout) (s flags : Nat) : Prop :=
  observe p flags 0 (seed p s) p.steps = reference p flags 0 s p.steps

def check (p : Layout) (s flags : Nat) : Bool :=
  record p flags 0 (offset p) (patch p s) p.steps == reference p flags 0 s p.steps

theorem sound (p : Layout) (s flags : Nat) (h : check p s flags = true) : Valid p s flags := by
  unfold check at h
  rw [exact_record, beq_iff_eq] at h
  exact h

/-- Shared template. The low bit is site −1152. See docs/queues.json. -/
def two : Layout := ⟨2, 24, 192, 6,
  0xcf9644447c7e64e9bcc3a6d3b783f81f991f51d0ae5167a3633d7219fed424c4219c1d8dde95b757e6307f22a199949a848be82e6c11594575e4367f01078a81166ac833d4b2f3f52dbfedaf601f427c5b37a084b542fa8613da47859b1e3b0fd409067810a2429c83e611426f80454fc4b1b090307fc61db1825d279b28a5c7d400a676f5ee590394e8f508f19dd1dd7f373ba9a1b3, 0⟩

/-- Shared template. The low bit is site −2025. See docs/queues.json. -/
def three : Layout := ⟨3, 25, 225, 9,
  0xcf9644447c7ea4e9bcc1d369dbc1fc0fcc8fa8e857024c4219e971a27f0cd2e4ccc479f00de1d8dde95b757e6307f22a18b28aebc80e05a2136c81a224b743253a4cfe020f15022cd59067a9509f16cde83a4331c4ff1ed0ed3b9f1f37652d50bea184f691e166c214e41f308a18695d4b1774fdaa51d3b4b14b7c022a7e258d848181a5c7d400a676f944b773be50ae12cd8019f020ee590394e8f508f118dfb3f0fce6185815489ca57c50b381e902077ea451e2b534957f3371746912e8b2c9fe4394681e0744af4c6f1ece615c05300235bfd39008eb5979e22df7a0f472f47cbe110909d0a9ec6142b2f831b86983e9bc6ff993866a99eb1f68a17301d2f0abfacfabc5b, 0⟩

set_option maxRecDepth 12000 in
theorem two_correct (s : Fin 8) (f : Fin 2) : Valid two s.val f.val := by
  apply sound
  decide +revert +kernel

set_option maxRecDepth 12000 in
theorem two_cross (r : Bool) (f : Fin 4) : Valid two (6+r.toNat) f.val := by
  apply sound
  decide +revert +kernel

set_option maxRecDepth 18000 in
theorem three_correct (s : Fin 16) : Valid three s.val 0 := by
  apply sound
  decide +revert +kernel

set_option maxRecDepth 18000 in
theorem three_cross (r : Bool) (f : Fin 4) : Valid three (14+r.toNat) f.val := by
  apply sound
  decide +revert +kernel

def iterate (p : Layout) (s : Nat) : Nat → Nat
  | 0 => s
  | i+1 => iterate p (update p s) i

def digits (p : Layout) (s : Nat) := (List.range (p.n+1)).map s.testBit

theorem reference_at (p : Layout) (s k m i : Nat) (hi : i ≤ m) :
    (reference p 0 k s m)[i]? = some (digits p (iterate p s i)) := by
  induction m generalizing k s i with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ m ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have quiet : change p 0 k = none := by simp [change]
      simp only [reference, quiet, List.getElem?_cons_succ, iterate]
      exact ih _ _ _ (by omega)

/-- Every claimed sample is taken directly from the same evolution of the
initial patch. There is no invocation of the encoder at a later tick. -/
theorem Valid.read {p : Layout} {s : Nat} (v : Valid p s 0) (k : Nat) (hk : k ≤ p.steps) :
    sample p (run (seed p s) (p.stride*k)) = digits p (iterate p s k) := by
  apply Option.some.inj
  rw [← uninterrupted p 0 _ _ _ hk, ← reference_at p s 0 _ _ hk, v]

theorem two_orbit (s : Fin 8) (k : Nat) (hk : k ≤ 6) :
    sample two (run (seed two s.val) (192*k)) = digits two (iterate two s.val k) :=
  (two_correct s 0).read k hk

theorem three_orbit (s : Fin 16) (k : Nat) (hk : k ≤ 9) :
    sample three (run (seed three s.val) (225*k)) = digits three (iterate three s.val k) :=
  (three_correct s).read k hk

/-- The samples are made immediately *before* a requested diagnostic
intervention. On an all-ones queue the first write is !r, the head
returns !r XOR w, and the next NAND writes r XOR w XOR h. -/
def response (p : Layout) (r : Bool) (f : Fin 4) (trace : List (List Bool)) : Bool :=
  let atSite := fun k j : Nat => (trace[k]?.getD [])[j]?
  (atSite 1 p.n == some (!r)) &&
  (atSite p.n 1 == some ((!r) ^^ f.val.testBit 0)) &&
  (atSite (p.n+1) p.n == some (r ^^ f.val.testBit 0 ^^ f.val.testBit 1))

theorem causal_two (r : Bool) (f : Fin 4) :
    response two r f (observe two f.val 0 (seed two (6+r.toNat)) 6) = true := by
  have e := two_cross r f
  unfold Valid at e
  change response two r f (observe two f.val 0 (seed two (6+r.toNat)) two.steps) = true
  rw [e]
  clear e
  decide +revert +kernel

theorem causal_three (r : Bool) (f : Fin 4) :
    response three r f (observe three f.val 0 (seed three (14+r.toNat)) 9) = true := by
  have e := three_cross r f
  unfold Valid at e
  change response three r f (observe three f.val 0 (seed three (14+r.toNat)) three.steps) = true
  rw [e]
  clear e
  decide +revert +kernel

/-- Truncating the template to the stated horizon matters. The blank
continuation of each witness already fails at the next sample. -/
theorem two_limit :
    sample two (run (seed two 0) 1344) ≠ digits two (iterate two 0 7) := by
  unfold seed
  rw [← unpack_advance, sample_unpack]
  decide +kernel

theorem three_limit :
    sample three (run (seed three 0) 2250) ≠ digits three (iterate three 0 10) := by
  unfold seed
  rw [← unpack_advance, sample_unpack]
  decide +kernel

/-- Each logical bit here is the XOR of two fixed sites. The starting
row includes a second copy of each input bit. The two strips are parts
of one row and the decoder never looks at a later time. -/
def four : Layout := ⟨4, 23, 230, 12,
  0x13b7827e07e491f51942b81084a2ab8d1d475cb6fe9bc4c05a2119bc37196e9696cb03286d0bd56fe0b1ae460fc8d8c590c34b161774a9a3a4d1c076f7ae640aa5f00b9f4f232603573c863b0b0af73b489037158687c659f3966eb19a0f86600946754461edafa0414f982f26d6dc1dea9c6473a4921854a95fc4f5b71bdb9a7b9fa65ebe7b4edd4eadfbbb8dc68955a0a51d1fdbab67495d34c6a9153ad94802e247dccd4008c5c0699e3f01a9e4e744a0beafaeca9d3bea8c7f788efab2425504762635860ac78fff0d275408a1e2e4de2f9e3d276aead2590f90d44233ca847df7f753183e7e5ddd10134386f482ac2869e5005d998304cece383d1b2d91fa71d94860c8faeb3ed95a624b0dbcb1501575e698735c60b4d42a377cd9ea70de37f397132fd1ac98c91b0693b0897560339687079b9a308618ca61f366c392622ba8db90ad48a3adccf3110192f07df4cd20622bb5766f81c3851b33e076ec9047b2d8180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cf9644447c7b64e9b661d36542ce7ceff49e02204c5701b817a403c9c32b3323d476eaf0aaba7896f8ed70278c25cb350d4e80bc01c665ddf01a448386fc8107f91925295689df0177d68b4786a7ae752616c3a9f9b5b380c344a95c00244323d70febbd29093dc680efa813bb07e209e695a0b0c8d0ecbad5116a350094aa48cb5ea942ce833b5e16147528db0e56ffceeadda0c90ffdd6ad4f33e82d32ac6852fbb210034e357d61eb32716b0a55fd3cbc1ce141fb00b7a4dd37eed830ac2eb677bd3d834fa547c2f70fbe1db88b3c0e419f854e345a120c6a38847b2abef201cbd90425c48a43135300611033dafc445097581af231ab81286b1765ba13ebc6ea7fb9a649f3fd748564645d7df9d593a4104eb54402ad357f278dae12a7255a632a76381490bfd4de4b1d5c22be9a75532186da219197f19a5de8ea5768221742fc370e3884d9492dd8f07d33d7628f820ec8a50734ce16255bad2f49faffde1b640b2, 6074⟩

set_option maxRecDepth 25000 in
theorem four_correct (s : Fin 32) : Valid four s.val 0 := by
  apply sound
  decide +revert +kernel

set_option maxRecDepth 25000 in
theorem four_cross (r : Bool) (f : Fin 4) : Valid four (30+r.toNat) f.val := by
  apply sound
  decide +revert +kernel

theorem four_orbit (s : Fin 32) (k : Nat) (hk : k ≤ 12) :
    sample four (run (seed four s.val) (230*k)) = digits four (iterate four s.val k) :=
  (four_correct s).read k hk

theorem causal_four (r : Bool) (f : Fin 4) :
    response four r f (observe four f.val 0 (seed four (30+r.toNat)) 12) = true := by
  have e := four_cross r f
  unfold Valid at e
  change response four r f (observe four f.val 0 (seed four (30+r.toNat)) four.steps) = true
  rw [e]
  clear e
  decide +revert +kernel

/-- The three specific causal response bits also appear on the primary
strip alone. This statement does not apply to the full five-bit word. -/
def primary : Layout := { four with separation := 0 }

set_option maxRecDepth 25000 in
theorem primary_response (r : Bool) (f : Fin 4) :
    response primary r f (observe primary f.val 0 (seed four (30+r.toNat)) 5) = true := by
  unfold seed
  rw [← exact_record]
  decide +revert +kernel

set_option maxRecDepth 25000 in
theorem four_limit :
    sample four (run (seed four 0) 2990) ≠ digits four (iterate four 0 13) := by
  unfold seed
  rw [← unpack_advance, sample_unpack]
  decide +kernel

end Rule30.FixedQueue
