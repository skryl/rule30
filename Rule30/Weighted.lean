import Rule30.PacketTables

/-!
Variable-latency packets. The reader sees a finite command list with
periodic padding to the left and an arbitrary continuation on the right.
Each certificate checks the last 24 sites of the unread tape at every
12-tick seam. More distant sites are protected by the light cone.
-/
namespace Rule30.Weighted
open Plan.Packed Packet

abbrev Op := Fin 6
abbrev Q := Fin 3

def plus : Op := 3
def minus : Op := 4
def pad : Op := 5

def width (c : Op) := if c = pad then 20 else 326
def code : Op → Nat
  | 0 => trit.command 0
  | 1 => trit.command 1
  | 2 => trit.command 2
  | 3 => 0x7101c40710fc7101c43f1c40710fc710fc7101c43f1c40710fc710fc710fc7101c40710fc710fc710
  | 4 => 0x7101c407101c43f1c43f1c43f1c407101c40710fc710fc7101c43f1c40710fc710fc710fc710fc710
  | 5 => 0xfc710

def act (c : Op) (q : Q) : Q := match c with
  | 0 | 4 => trit.act 0 q
  | 1 | 3 => trit.act 1 q
  | 2 => trit.act 2 q
  | 5 => q

/-- Count time in units of twelve physical ticks. -/
def units (c : Op) (q : Q) : Nat :=
  if c = pad then 1
  else if c = plus ∧ q = 2 then 19
  else if c = minus ∧ q = 1 then 17
  else 18

/-- The three possible 24-bit endings. Each long command ends in AAA.
The short padding command is one B. -/
def seam : Fin 3 → Nat
  | 0 => 0x1c4071
  | 1 => 0xfc7101
  | 2 => 0xfc710f

def extend (r : Fin 3) (c : Op) : Fin 3 :=
  if c = pad then (if r = 0 then 1 else 2) else 0

theorem join_ok (r : Fin 3) (c : Op) :
    let v := join 1 24 (seam r) (code c)
    agree (width c) (evolve v 12) v = true ∧
    agree 24 (v >>> width c) (seam (extend r c)) = true := by
  decide +revert +kernel

/-- The list is in *execution* order. Its first word ends just before j. -/
def Tape (x : Row) (j : Int) : List Op → Prop
  | [] => ∀ k : Nat, Has x (j-20*(k+1)) 20 (code pad)
  | c::cs => Has x (j-width c) (width c) (code c) ∧ Tape x (j-width c) cs

def Steady (x : Row) (j : Int) :=
  ∀ i < j-24, run x 12 (i+12) = x i

variable {x : Row} {j : Int} {cs : List Op} {q : Q}

private theorem blank_ok :
    let b := code pad
    let v := join 1 20 b (join 1 20 b b)
    agree 36 (evolve v 12) v = true ∧
    agree 24 (v >>> 36) (seam 2) = true := by
  decide +kernel

theorem Tape.shift {y : Row} (h : Tape x j cs) (d : Int)
    (moved : ∀ i < j, y (i+d) = x i) : Tape y (j+d) cs := by
  induction cs generalizing j with
  | nil =>
    intro k i hi
    have src := h k i hi
    rw [src, show j+d-20*(↑k+1)+↑i = j-20*(↑k+1)+↑i+d by omega, moved _ (by omega)]
  | cons c cs ih =>
    rw [Tape] at h ⊢
    constructor
    · intro i hi
      rw [h.1 i hi, show j+d-↑(width c)+↑i = j-↑(width c)+↑i+d by omega, moved _ (by omega)]
    · rw [show j+d-↑(width c) = j-↑(width c)+d by omega]
      exact ih h.2 (fun i hi => moved i (by omega))

theorem valid_tail {n a r : Nat} (h : Has x j (n+24) a)
    (ok : agree n (evolve a 12) a = true ∧ agree 24 (a >>> n) r = true) :
    Has x (j+n) 24 r ∧ ∀ i, j ≤ i → i < j+n → run x 12 (i+12) = x i := by
  constructor
  · have clip : Has x (j+n) 24 (a >>> n) := by
      intro i hi
      rw [Nat.testBit_shiftRight,h (n+i) (by omega)]
      congr 1
      omega
    exact clip.replace (Nat.le_refl _) ok.2
  · intro i lo hi
    have after := (h.after (m:=n) 12 (by omega)).replace (Nat.le_refl _) ok.1
    have eq := after (i-j).toNat (by omega)
    rwa [h _ (by omega), show j+↑(i-j).toNat = i by omega,
      show j+↑(12:Nat)+↑(i-j).toNat = i+12 by omega, eq_comm] at eq

theorem Tape.safe (h : Tape x j cs) : Steady x j ∧ ∃ r, Has x (j-24) 24 (seam r) := by
  induction cs generalizing j with
  | nil =>
    have segment (k : Nat) : Has x (j-20*(↑k+3)) (36+24)
        (join 1 20 (code pad) (join 1 20 (code pad) (code pad))) := by
      have a := h (k+2)
      have b := h (k+1)
      have c := h k
      rw [show j-20*(↑(k+2)+1) = j-20*(↑k+3) by omega] at a
      rw [show j-20*(↑(k+1)+1) = j-20*(↑k+3)+↑(20:Nat) by omega] at b
      rw [show j-20*(↑k+1) = j-20*(↑k+3)+↑(20:Nat)+↑(20:Nat) by omega] at c
      exact a.append (b.append c)
    constructor
    · intro i hi
      let k := ((j-i-25)/20).toNat
      exact (valid_tail (segment k) blank_ok).2 i (by unfold k; omega) (by unfold k; omega)
    · refine ⟨2,?_⟩
      have last := (valid_tail (segment 0) blank_ok).1
      rwa [show j-20*(↑(0:Nat)+3)+↑(36:Nat) = j-24 by omega] at last
  | cons c cs ih =>
    rw [Tape] at h
    obtain ⟨steady,r,tail⟩ := ih h.2
    have word := h.1
    rw [show j-↑(width c) = j-↑(width c)-24+↑(24:Nat) by omega] at word
    have both := tail.append word
    rw [Nat.add_comm] at both
    obtain ⟨last,unchanged⟩ := valid_tail both (join_ok r c)
    constructor
    · intro i hi
      by_cases old : i < j-↑(width c)-24
      · exact steady _ old
      exact unchanged _ (by omega) (by omega)
    · refine ⟨extend r c,?_⟩
      rwa [show j-↑(width c)-24+↑(width c) = j-24 by omega] at last

structure Ready (x : Row) (j : Int) (q : Q) (cs : List Op) : Prop where
  tape : Tape x j cs
  reg : Has x j 16 (trit.state q)

def cells : List Op → Nat
  | [] => 0
  | c::cs => width c + cells cs

/-- Bits of the initial tape, counting outwards from the register. -/
def back : List Op → Nat → Bool
  | [], k => (code pad).testBit (19-k%20)
  | c::cs, k => if k < width c then (code c).testBit (width c - 1 - k)
                else back cs (k-width c)

def initial (j : Int) (q : Q) (cs : List Op) : Row := fun i =>
  if i < j then back cs (j-i-1).toNat
  else (trit.state q &&& ones 16).testBit (i-j).toNat

theorem tape_of_back (h : ∀ k : Nat, x (j-1-k) = back cs k) : Tape x j cs := by
  induction cs generalizing j with
  | nil =>
    intro k i hi
    have z := h (19-i+20*k)
    have eq : (19-i+20*k)%20 = 19-i := by omega
    rw [back,eq,show 19-(19-i) = i by omega,
      show j-1-↑(19-i+20*k) = j-20*(↑k+1)+↑i by omega] at z
    exact z.symm
  | cons c cs ih =>
    constructor
    · intro i hi
      have z := h (width c-1-i)
      rw [back, if_pos (show width c-1-i < width c by omega),
        show width c-1-(width c-1-i) = i by omega,
        show j-1-↑(width c-1-i) = j-↑(width c)+↑i by omega] at z
      exact z.symm
    · apply ih
      intro k
      have z := h (k+width c)
      rwa [back, if_neg (show ¬k+width c < width c by omega),
        Nat.add_sub_cancel, show j-1-↑(k+width c) = j-↑(width c)-1-↑k by omega] at z

theorem initialized (j : Int) (q : Q) (cs : List Op) : Ready (initial j q cs) j q cs := by
  constructor
  · apply tape_of_back
    intro k
    rw [initial, if_pos (by omega), show (j-(j-1-↑k)-1).toNat = k by omega]
  · intro i hi
    simp [initial, show ¬(j+↑i < j) by omega, show j+↑i-j = ↑i by omega, Nat.testBit_and, hi]

theorem Ready.pad_extra (h : Ready x j q []) : Ready x j q [pad] := by
  refine ⟨⟨?_,?_⟩, h.reg⟩
  · simpa [width] using h.tape 0
  · intro k
    have a := h.tape (k+1)
    rw [show width pad = 20 by decide,
      show j-↑(20:Nat)-20*(↑k+1)=j-20*(↑(k+1)+1) by omega]
    exact a

theorem tails (j : Int) (q : Q) (cs : List Op) :
    (∀ i < j-↑(cells cs), initial j q cs i =
      (code pad).testBit (19-(j-↑(cells cs)-1-i).toNat%20)) ∧
    ∀ i ≥ j+16, initial j q cs i = false := by
  constructor
  · intro i hi
    rw [initial, if_pos (by omega)]
    induction cs generalizing j with
    | nil => simp [cells,back,show j-i-1 = j-1-i by omega]
    | cons c cs ih =>
      rw [cells,Int.natCast_add] at hi ⊢
      rw [back,if_neg (by omega),show (j-i-1).toNat - width c =
        (j-↑(width c)-i-1).toNat by omega, ih _ (by omega)]
      rw [show j-↑(width c)-↑(cells cs) = j-(↑(width c)+↑(cells cs)) by omega]
  · intro i hi
    simp [initial, show ¬i < j by omega,Nat.testBit_and, show ¬(i-j).toNat < 16 by omega]

/-- Keep the entire prefix guaranteed by the local loss table. -/
def shrink (n a : Nat) : Nat :=
  if 6 ≤ n then n - loss ((a >>> (n-6)) &&& 63) else 0

def chunk (n a : Nat) : Nat → Nat × Nat
  | 0 => (n,a)
  | k+1 => chunk (shrink n a) (evolve (a &&& ones n) 3) k

theorem chunk_le (n a k : Nat) : (chunk n a k).1 ≤ n := by
  induction k generalizing n a with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [chunk]
    apply Nat.le_trans (ih _ _)
    unfold shrink
    split <;> omega

theorem chunk_sound {n a : Nat} (h : Has x j n a) (k : Nat)
    (good : 0 < (chunk n a k).1) :
    Has (run x (3*k)) (j+↑(3*k)) (chunk n a k).1 (chunk n a k).2 := by
  induction k generalizing x j n a with
  | zero => simpa [chunk,run] using h
  | succ k ih =>
    simp only [chunk] at good ⊢
    have enough := Nat.lt_of_lt_of_le good (chunk_le _ _ _)
    have fit : 6 ≤ n ∧ shrink n a + loss ((a >>> (n-6)) &&& 63) ≤ n := by
      unfold shrink at enough ⊢
      split at enough <;> split <;> omega
    have pass := h.three fit.1 fit.2
    rw [Nat.mul_succ, show 3*k+3 = 3+3*k by omega,run_add,Int.natCast_add,← Int.add_assoc]
    exact ih pass good

def verifyWidth (size s target n a : Nat) : Nat → Bool
  | 0 => decide (24+size ≤ n) && agree (24+size) a (join 1 24 s target)
  | k+1 =>
    let z := chunk n a 4
    decide (24 ≤ z.1) && agree 24 z.2 s && verifyWidth size s target z.1 z.2 k

abbrev verify := verifyWidth 16

def gate (r : Fin 3) (c : Op) (q : Q) :=
  verify (seam r) (trit.state (act c q)) (24+(width c+16))
    (join 1 24 (seam r) (join 1 (width c) (code c) (trit.state q))) (units c q)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem gates : ∀ r c q, gate r c q = true := by decide +kernel

theorem verify_sound {s target n a t : Nat} (h : Tape x j cs)
    (last : Has x (j-24) 24 s) (input : Has x (j-24) n a)
    (ok : verify s target n a t = true) :
    Tape (run x (12*t)) (j+↑(12*t)) cs ∧
    Has (run x (12*t)) (j+↑(12*t)) 16 target := by
  induction t generalizing x j n a with
  | zero =>
    simp only [verify,verifyWidth,Bool.and_eq_true,decide_eq_true_eq] at ok
    have reg := (Has.split (n:=24) (m:=16) (input.replace ok.1 ok.2)).2
    simpa [run] using And.intro h reg
  | succ t ih =>
    simp only [verify,verifyWidth,Bool.and_eq_true,decide_eq_true_eq] at ok
    have mid := chunk_sound input 4 (by have := ok.1.1; omega)
    rw [show 3*4 = 12 by decide, show j-24+↑(12:Nat) = j+12-24 by omega] at mid
    have same := mid.replace ok.1.1 ok.1.2
    have moved : Tape (run x 12) (j+12) cs := by
      apply h.shift 12
      intro i hi
      by_cases far : i < j-24
      · exact h.safe.1 i far
      have eq := (same (i-(j-24)).toNat (by omega)).symm.trans (last _ (by omega))
      rwa [show j+12-24+↑(i-(j-24)).toNat = i+12 by omega,
        show j-24+↑(i-(j-24)).toNat = i by omega] at eq
    rw [Nat.mul_succ, show 12*t+12 = 12+12*t by omega,run_add,Int.natCast_add,← Int.add_assoc]
    exact ih moved same mid ok.2

theorem Ready.next {c : Op} (h : Ready x j q (c::cs)) :
    Ready (run x (12*units c q)) (j+↑(12*units c q)-width c) (act c q) cs := by
  have tape := h.tape
  rw [Tape] at tape
  obtain ⟨r,last⟩ := tape.2.safe.2
  have both := tape.1.append (m:=16) (b:=trit.state q)
    (by rw [Int.sub_add_cancel]; exact h.reg)
  have start := last.append (m:=width c+16) (b:=join 1 (width c) (code c) (trit.state q))
    (by rw [show j-↑(width c)-24+↑(24:Nat) = j-↑(width c) by omega]; exact both)
  have pass := verify_sound tape.2 last start (gates r c q)
  rw [show j+↑(12*units c q)-↑(width c) = j-↑(width c)+↑(12*units c q) by omega]
  exact ⟨pass.1,pass.2⟩

end Rule30.Weighted
