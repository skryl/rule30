import Rule30.ForwardKernel

/-!
Composition of the literal gate and the short return path. Every
intervention theorem concerns one diagnostic change to one site.
The original computation evolves without edits.
-/
namespace Rule30.Forward
open Packet Plan.Packed Stride Cert

abbrev Ready := reader.Ready

variable {r : Row} {j : Int} {x z : Bool} {w : Nat → Op}

theorem read (h : Ready r j x w) : r j = x := by
  have e := h.reg 0 (by decide)
  change (state x).testBit 0 = r (j+↑(0:Nat)) at e
  cases x <;> simpa [state] using e.symm

/-- Changing just the operand site preserves the whole program and
all other register sites, so every subsequent instruction sees a
valid new operand. -/
theorem replace (h : Ready r j x w) (z : Bool) : Ready (put r j z) j z w := by
  constructor
  · have p : Has r j 4 (state x) := h.reg
    have a := edited p 0 z
    rw [Int.natCast_zero,Int.add_zero] at a
    have ok : agree 4 (edit (state x) 0 z) (state z) = true := by
      cases x <;> cases z <;> decide
    exact a.replace (Nat.le_refl _) ok
  · intro k i hi
    rw [h.tape k i hi, put, if_neg]
    change i < 456 at hi
    change j - (456:Int)*(k+1)+↑i ≠ j
    omega

theorem next (h : Ready r j x w) :
    Ready (run r 312) (j-144) (act (w 0) x) (fun k => w (k+1)) := by
  rw [show j-144 = j+↑reader.ticks-↑reader.width by
    change j-144 = j+(312:Int)-456
    omega]
  exact h.next valid

private theorem strip_of (h : Ready r j x w) :
    Has r (j-912) 916 (strip (w 1) (w 0) x) := by
  have a : Has r (j-456) 456 (packet (w 0)) := h.tape 0
  have b : Has r (j-912) 456 (packet (w 1)) := h.tape 1
  have c : Has r j 4 (state x) := h.reg
  have last := a.append (m:=4) (b:=state x)
    (by rw [show j-456+↑(456:Nat)=j by omega]; exact c)
  exact b.append (m:=460) (b:=join 1 456 (packet (w 0)) (state x))
    (by rw [show j-912+↑(456:Nat)=j-456 by omega]; exact last)

private theorem early (h : Ready r j x w) :
    Has (run r 14) (j-898) 897 (a14 (w 1) (w 0) x) := by
  have a := sound (strip_of h) (to14 _ _ _).1
  rwa [(times x).1,show j-912+↑(14:Nat)=j-898 by omega] at a

private theorem sample14 (h : Ready r j x w) : run r 14 (j-8) = x := by
  have a := early h 890 (by decide)
  rw [(to14 _ _ _).2,show j-898+↑(890:Nat)=j-8 by omega] at a
  exact a.symm

private theorem tick15 (h : Ready r j x w) (z : Bool) :
    Has (run (put (run r 14) (j-8) z) 1) (j-897) 895 (a15 (w 1) (w 0) x z) := by
  have put14 := edited (early h) 890 z
  rw [show j-898+↑(890:Nat)=j-8 by omega] at put14
  have e := (put14.after (m:=895) 1 (by decide)).replace (Nat.le_refl _)
    (to15 (w 1) (w 0) x z).1
  rwa [show j-898+↑(1:Nat)=j-897 by omega] at e

private theorem ordinary15 (h : Ready r j x w) :
    Has (run r 15) (j-897) 895 (a15 (w 1) (w 0) x x) := by
  have e := tick15 h x
  have same : put (run r 14) (j-8) x = run r 14 := by
    funext i
    by_cases hi : i = j-8
    · rw [hi,put,if_pos rfl,sample14 h]
    · exact if_neg hi
  rwa [same,← run_add] at e

private theorem changed15 (h : Ready r j x w) (z : Bool) :
    Has (put (run r 15) (j-7) (!z)) (j-897) 895 (a15 (w 1) (w 0) x z) := by
  have e := (edited (ordinary15 h) 890 (!z)).replace (Nat.le_refl _)
    (to15 (w 1) (w 0) x z).2.1
  rwa [show j-897+↑(890:Nat)=j-7 by omega] at e

private theorem changed16 (h : Ready r j x w) (z : Bool) :
    Has (put (run r 16) (j-8) z) (j-896) 893 (a16 (w 1) (w 0) x z) := by
  have e := (edited ((ordinary15 h).after (m:=893) 1 (by decide)) 888 z).replace
    (Nat.le_refl _) (to16 (w 1) (w 0) x z).2
  rwa [← run_add,show j-897+↑(1:Nat)=j-896 by omega,
    show j-896+↑(888:Nat)=j-8 by omega] at e

private theorem back {d c : Op}
    (h : Has r (j-897) 895 (a15 d c x z)) :
    r (j-7) = !z ∧ run r 1 (j-8) = z := by
  have here := h 890 (by decide)
  have then_ := h.after (m:=893) 1 (by decide) 888 (by decide)
  rw [show j-897+↑(890:Nat)=j-7 by omega,(to15 _ _ _ _).2.2] at here
  rw [show j-897+↑(1:Nat)+↑(888:Nat)=j-8 by omega,(to16 _ _ _ _).1] at then_
  exact ⟨here.symm,then_.symm⟩

private theorem recover {q : Row} {delay : Nat}
    (h : Ready r j x w) (horizon : delay ≤ 312)
    (far : ∀ k < j-20, q k = run r delay k)
    (out : Has (run q (312-delay)) (j-600) 460 (answer (w 1) (w 0) z)) :
    Ready (run q (312-delay)) (j-144) (act (w 0) z) (fun k => w (k+1)) := by
  have both := Has.split (n:=456) (m:=4) (a:=packet (w 1))
    (b:=state (act (w 0) z)) out
  rw [show j-600+↑(456:Nat)=j-144 by omega] at both
  refine ⟨both.2,?_⟩
  intro k
  cases k with
  | zero =>
    rw [show reader.start (j-144) 0 = j-600 by
      change j-144-(456:Int)*(0+1) = j-600; omega]
    exact both.1
  | succ k =>
    intro i hi
    rw [(next h).tape (k+1) i hi,show 312=delay+(312-delay) by omega,run_add,Nat.add_sub_cancel_left]
    apply light_cone
    intro m _ upper
    apply (far _ _).symm
    change i < 456 at hi
    change m ≤ j-144-(456:Int)*(↑(k+1:Nat)+1)+↑i+↑(312-delay:Nat) at upper
    omega

private theorem finish15 {q : Row}
    (h : Ready r j x w) (far : ∀ k < j-20, q k = run r 15 k)
    (a : Has q (j-897) 895 (a15 (w 1) (w 0) x z)) :
    Ready (run q 297) (j-144) (act (w 0) z) (fun k => w (k+1)) := by
  apply recover (delay:=15) h (by decide) far
  have e := sound a (from15 _ _ _ _)
  rwa [(times x).2.1,show j-897+↑(297:Nat)=j-600 by omega] at e

/-- Every instruction copies x to site j−8, writes its complement one
site to the right and returns x to the copy site two ticks after the
first visit. The result of the next operation is available to repeat
this path immediately. -/
theorem loop (h : Ready r j x w) :
    run r 14 (j-8) = x ∧ run r 15 (j-7) = !x ∧ run r 16 (j-8) = x ∧
    Ready (run r 312) (j-144) (act (w 0) x) (fun k => w (k+1)) := by
  have b := back (ordinary15 h)
  rw [← run_add] at b
  exact ⟨sample14 h,b.1,b.2,next h⟩

/-- Change only the copy at tick 14. The changed bit is used for
the rightward write, the return and all subsequent computation. -/
theorem change_copy (h : Ready r j x w) (z : Bool) :
    let a := put (run r 14) (j-8) z
    run a 1 (j-7) = !z ∧ run a 2 (j-8) = z ∧
    Ready (run a 298) (j-144) (act (w 0) z) (fun k => w (k+1)) := by
  have b := back (tick15 h z)
  rw [← run_add] at b
  have e := finish15 h (q:=run (put (run r 14) (j-8) z) 1) (by
    intro k hk
    rw [show 15 = 14+1 by decide, run_add]
    apply light_cone
    intro i _ hi
    exact if_neg (by omega))
      (tick15 h z)
  rw [← run_add] at e
  exact ⟨b.1,b.2,e⟩

/-- Change only the rightward write, leaving all other bits alone. -/
theorem change_write (h : Ready r j x w) (z : Bool) :
    let b := put (run r 15) (j-7) (!z)
    run b 1 (j-8) = z ∧
    Ready (run b 297) (j-144) (act (w 0) z) (fun k => w (k+1)) := by
  exact ⟨(back (changed15 h z)).2,finish15 h
    (by intro k hk; exact if_neg (by omega)) (changed15 h z)⟩

/-- Change only the returned cell. Its new value is the argument
of the gate, regardless of the earlier copy and write. -/
theorem change_return (h : Ready r j x w) (z : Bool) :
    let d := put (run r 16) (j-8) z
    Ready (run d 296) (j-144) (act (w 0) z) (fun k => w (k+1)) := by
  apply recover (delay:=16) h (by decide)
  · intro k hk; exact if_neg (by omega)
  · have e := sound (changed16 h z) (from16 _ _ _ _)
    rwa [(times x).2.2,show j-896+↑(296:Nat)=j-600 by omega] at e

/-- The instruction at position k is a Boolean gate f and an external
argument y. The other argument is the value returned by the previous
instruction, or the initial operand at the first instruction. -/
abbrev Program := Nat → Gate × Bool

def compile (p : Program) : Nat → Op := fun k => opcode (p k).1 (p k).2

def eval (p : Program) (s : Bool) : Nat → Bool
  | 0 => s
  | k+1 => value (p k).1 (eval p s k) (p k).2

def seed (p : Program) (s : Bool) := reader.initial s (compile p)

theorem initialized (p : Program) (s : Bool) : Ready (seed p s) 0 s (compile p) :=
  reader.initialized valid _ _

theorem execution (p : Program) (h : Ready r j x (compile p)) (k : Nat) :
    Ready (run r (312*k)) (j-144*k) (eval p x k)
      (fun i => compile p (i+k)) := by
  induction k with
  | zero => simpa [run,eval]
  | succ k ih =>
    rw [Nat.mul_succ, run_add,show j-144*↑(k+1) = j-144*k-144 by omega]
    have n := next ih
    rw [Nat.zero_add,show act (compile p k) (eval p x k) = value (p k).1 (eval p x k)
      (p k).2 from table _ _ _] at n
    rw [eval]
    exact (show (fun i => compile p (i+1+k)) = (fun i => compile p (i+(k+1))) from
      funext fun i => by rw [show i+1+k=i+(k+1) by omega]) ▸ n

/-- Both the raw result and the common three-site guard recur, and
the same short return path follows the result of every instruction. -/
theorem program (p : Program) (s : Bool) (k : Nat) :
    let y := eval p s k
    let t := 312*k
    let i := (-144:Int)*k
    Has (run (seed p s) t) i 4 (state y) ∧
    run (seed p s) t i = y ∧
    run (seed p s) (t+14) (i-8) = y ∧
    run (seed p s) (t+15) (i-7) = !y ∧
    run (seed p s) (t+16) (i-8) = y := by
  have h := execution p (initialized p s) k
  rw [show 0-144*(k:Int) = -144*k by omega] at h
  have l := loop h
  rw [← run_add,← run_add,← run_add] at l
  exact ⟨h.reg,read h,l.1,l.2.1,l.2.2.1⟩

/-- Every later result after changing a returned bit in a diagnostic
copy. The clock, packet sequence and arbitrary right exterior are kept. -/
theorem resumed (p : Program) (h : Ready r j x (compile p)) (z : Bool) (m : Nat) :
    let a := put (run r 16) (j-8) z
    run a (296 + 312*m) (j-144-144*m) =
      eval (fun k => p (k+1)) (value (p 0).1 z (p 0).2) m := by
  have h' := change_return h z
  change Ready _ _ (act (opcode (p 0).1 (p 0).2) z) _ at h'
  rw [table] at h'
  dsimp only
  rw [run_add]
  exact read (execution (fun k => p (k+1)) h' m)

def gates (f : Gate) (b : Nat → Bool) : Program := fun i => (f,b i)

theorem nand_fold (b : Nat → Bool) (s : Bool) (k : Nat) :
    let x := seed (gates 7 b) s
    run x (312*(k+1)) (-144*↑(k+1:Nat)) =
      !(run x (312*k) (-144*k) && b k) := by
  simp only [(program (gates 7 b) s k).2.1,(program (gates 7 b) s (k+1)).2.1,eval,
    gates,nand]

/-- Exactly when a difference in the incoming raw bit survives a
sequence of NAND packets. A single false argument erases dependence. -/
theorem dependence (b : Nat → Bool) (x : Bool) (k : Nat) :
    eval (gates 7 b) x k ≠ eval (gates 7 b) (!x) k ↔
    ∀ i < k, b i = true := by
  induction k with
  | zero => cases x <;> simp [eval]
  | succ k ih =>
    have both : (∀ i < k+1, b i = true) ↔ (∀ i < k, b i = true) ∧ b k = true := by
      constructor
      · exact fun p => ⟨fun i hi => p i (by omega),p k (by omega)⟩
      · rintro ⟨p,q⟩ i hi
        by_cases eq : i = k
        · exact eq ▸ q
        exact p _ (by omega)
    rw [both,← ih,eval,eval]
    change value 7 _ (b k) ≠ value 7 _ (b k) ↔ _
    rw [nand,nand]
    cases b k <;> simp

/-- An effective finite patch. After the supplied instructions, use
gate 12 (the first projection) and a fixed argument forever. -/
def finite (u : List (Gate × Bool)) : Program := fun k => u[k]?.getD (12,false)

theorem fixed_tails (u : List (Gate × Bool)) (s : Bool) :
    (∀ i < -456*(u.length:Int), seed (finite u) s i =
      (packet 2).testBit (455-(-i-1).toNat%456)) ∧
    ∀ i ≥ 4, seed (finite u) s i = false := by
  constructor
  · intro i hi
    have hn : i < 0 := by omega
    have ge : u.length ≤ (-i-1).toNat/456 := by omega
    have ho : compile (finite u) ((-i-1).toNat/456) = 2 := by
      rw [compile, finite, List.getElem?_eq_none ge]
      decide
    simp only [seed,Machine.initial,hn,if_true,show reader.width = 456 by rfl,ho]
    rfl
  · intro i hi
    simp only [seed,Machine.initial,if_neg (by omega : ¬i<0),Nat.testBit_and,ones_bit,
      show reader.size=4 by rfl, decide_eq_false (show ¬i.toNat<4 by omega),Bool.and_false]

theorem retained (u : List (Gate × Bool)) (s : Bool) (k : Nat) :
    run (seed (finite u) s) (312*(u.length+k)) (-144*↑(u.length+k:Nat)) =
      eval (finite u) s u.length := by
  rw [(program (finite u) s _).2.1]
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : finite u (u.length+k) = (12,false) := by
      rw [finite,List.getElem?_eq_none (by omega : u.length ≤ u.length+k)]
      rfl
    rw [← Nat.add_assoc,eval,ih,h]
    exact (show ∀ x, value 12 x false = x by decide) _


/-- Toggle just the return site at any clock of a NAND computation.
Exactly the all-ones prefixes of the remaining data transmit the change. -/
theorem sensitivity (b : Nat → Bool) (s : Bool) (k m : Nat) :
    let p := gates 7 b
    let t := 312*k
    let i := -144*(k:Int)
    let a := put (run (seed p s) (t+16)) (i-8) (!(eval p s k))
    run a (296+312*m) (i-144-144*m) ≠
      run (seed p s) (t+312*(m+1)) (i-144-144*m) ↔
      ∀ l < m+1, b (l+k) = true := by
  let p := gates 7 b
  let q := fun l => b (l+k)
  let v := eval p s k
  have a := execution p (initialized p s) k
  rw [show 0-144*(k:Int) = -144*k by omega] at a
  have edited_run := resumed (gates 7 q) a (!v) m
  have ordinary_run := read (execution (gates 7 q) a (m+1))
  have unfold_step (z : Bool) :
      eval (gates 7 q) z (m+1) =
        eval (fun l => gates 7 q (l+1)) (value 7 z (q 0)) m := by
    clear edited_run ordinary_run
    induction m with
    | zero => rfl
    | succ n ih =>
      rw [eval, ih, eval]
  rw [show -144*(k:Int)-144*↑(m+1:Nat) = -144*k-144-144*m by omega,
    ← run_add] at ordinary_run
  dsimp only at edited_run ⊢
  rw [← run_add] at edited_run
  rw [edited_run,ordinary_run]
  change eval (fun l => gates 7 q (l+1)) (value 7 (!v) (q 0)) m ≠
    eval (gates 7 q) v (m+1) ↔ _
  rw [← unfold_step, ne_comm, dependence]

private theorem coast (h : Has r j 4 (state x)) (blank : ∀ i ≥ j+4, r i = false)
    (k : Nat) : Has (run r (4*k)) (j+4*k) 4 (state x) ∧
    ∀ i ≥ j+4*k+4, run r (4*k) i = false := by
  induction k with
  | zero => simpa [run] using And.intro h blank
  | succ k ih =>
    have more : Has (run r (4*k)) (j+4*k+↑(4:Nat)) 8 0 := by
      intro i _
      rw [ih.2 _ (by omega)]
      simp
    have whole := ih.1.append more
    have keep : agree 4 (evolve (join 1 4 (state x) 0) 4) (state x) = true := by
      cases x <;> decide
    rw [Nat.mul_succ,run_add,show j+4*↑(k+1) = j+4*k+↑(4:Nat) by omega]
    refine ⟨(whole.after (m:=4) 4 (by decide)).replace (Nat.le_refl _) keep,?_⟩
    intro i hi
    have zero : Has (run r (4*k)) (i-4) 9 0 := by
      intro p _
      rw [ih.2 _ (by omega)]
      simp
    have z := zero.after (m:=1) 4 (by decide) 0 (by decide)
    rw [show i-4+↑(4:Nat)+↑(0:Nat)=i by omega] at z
    exact z.symm

/-- The original input and latest result can both be read as raw
sites at every checkpoint, separated by exactly 456*k sites. -/
theorem simultaneous (p : Program) (s : Bool) (k : Nat) :
    run (seed p s) (312*k) (-144*k) = eval p s k ∧
    run (seed p s) (312*k) (312*k) = s := by
  have blank : ∀ i ≥ (0:Int)+4, seed p s i = false := by
    intro i hi
    simp only [seed,Machine.initial,if_neg (by omega : ¬i<0),Nat.testBit_and,ones_bit,
      show reader.size=4 by rfl, decide_eq_false (show ¬i.toNat<4 by omega),Bool.and_false]
  have e := (coast (x:=s) (initialized p s).reg blank (78*k)).1 0 (by decide)
  rw [show 4*(78*k) = 312*k by omega,
    show (0:Int)+4*↑(78*k:Nat)+↑(0:Nat) = 312*k by omega] at e
  refine ⟨(program p s k).2.1,?_⟩
  cases s <;> simpa [state] using e.symm


/-- The two alternatives occupy disjoint physical fields. The earlier
operand controls which one becomes the new operand. -/
def options (a b : Bool) : Op :=
  ⟨a.toNat+2*b.toNat,by cases a <;> cases b <;> decide⟩

def firstMask := packet 0 ^^^ packet 1
def secondMask := packet 0 ^^^ packet 2

theorem separate (a b : Bool) :
    packet (options a b) =
      packet 0 ^^^ (if a then firstMask else 0) ^^^ (if b then secondMask else 0) ∧
    firstMask &&& secondMask = 0 ∧
    firstMask &&& ones 84 = 0 ∧ firstMask >>> 208 = 0 ∧
    secondMask &&& ones 294 = 0 ∧ secondMask >>> 316 = 0 ∧
    firstMask ≠ 0 ∧ secondMask ≠ 0 := by
  decide +revert +kernel

theorem mux (h : Ready r j x w) (a b : Bool) (op : w 0 = options a b) :
    Ready (run r 312) (j-144) (if x then b else a) (fun k => w (k+1)) := by
  have use : act (options a b) x = if x then b else a := by
    cases a <;> cases b <;> cases x <;> decide
  have n := next h
  rwa [op,use] at n

end Rule30.Forward
