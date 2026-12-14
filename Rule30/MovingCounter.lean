import Rule30.Locality

/-!
A two-bit reversible register inside a moving prefix. The two data bits
occupy individual sites. At each checkpoint the same three separator bits
return, and the whole assembly moves two sites left in four ticks.

The period-four tails 0100 and 1110 respectively sustain a binary
decrementer and a controlled NOT. The last sections add three-bit gates.
-/
namespace Rule30.MovingCounter

def turn (x : Row) : Row := fun i => run x 4 (i-2)
def frame (x : Row) (k : Nat) : Row := fun i => run x (4*k) (i-2*k)

private theorem translate (x : Row) (j : Int) (t : Nat) (i : Int) :
    run (fun a => x (a-j)) t i = run x t (i-j) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [run, step, ih]
    congr 2 <;> omega

theorem frame_zero (x : Row) : frame x 0 = x := by
  funext i
  simp [frame,run]

theorem frame_succ (x : Row) (k : Nat) : frame x (k+1) = turn (frame x k) := by
  funext i
  unfold turn frame
  rw [Nat.mul_succ,run_add,translate]
  congr 1
  omega

private def two (a b c d e : Bool) :=
  localRule (localRule a b c) (localRule b c d) (localRule c d e)
private def three (a b c d e f g : Bool) :=
  localRule (two a b c d e) (two b c d e f) (two c d e f g)
private def four (a b c d e f g h i : Bool) :=
  localRule (three a b c d e f g) (three b c d e f g h) (three c d e f g h i)

private theorem expand (x : Row) (i : Int) : turn x i =
    four (x (i-6)) (x (i-5)) (x (i-4)) (x (i-3)) (x (i-2)) (x (i-1))
      (x i) (x (i+1)) (x (i+2)) := by
  simp only [turn,run,step,four,three,two]
  congr 5 <;> omega

/-- Sites -6 through -1 carry C01110 in order. -/
structure Command (x : Row) (c : Bool) : Prop where
  mode : x (-6) = c
  at5 : x (-5) = false
  at4 : x (-4) = true
  at3 : x (-3) = true
  at2 : x (-2) = true
  at1 : x (-1) = false

/-- Sites 0 through 4 carry A110B in order. -/
structure Register (x : Row) (a b : Bool) : Prop where
  low : x 0 = a
  at1 : x 1 = true
  at2 : x 2 = true
  at3 : x 3 = false
  high : x 4 = b

variable {x : Row} {c a b : Bool}

/-- Only eleven prescribed cells are necessary. The bits on both sides
of the packet are arbitrary. False flips the low bit, true preserves it.
In either case the high bit toggles precisely when the old low bit was zero. -/
theorem Register.act (h : Register x a b) (u : Command x c) :
    Register (turn x) (a ^^ !c) (b ^^ !a) := by
  have table (v w r s t : Bool) :
      four v false true true true false w true true = (w ^^ !v) ∧
      four false true true true false w true true false = true ∧
      four true true true false w true true false r = true ∧
      four true true false w true true false r s = false ∧
      four true false w true true false r s t = (r ^^ !w) := by
    decide +revert +kernel
  obtain ⟨p,q,r,s,t⟩ := table c a b (x 5) (x 6)
  constructor <;> rw [expand] <;>
    simp only [Int.reduceSub,Int.reduceAdd,u.mode,u.at5,u.at4,u.at3,u.at2,u.at1,
      h.low,h.at1,h.at2,h.at3,h.high]
  · exact p
  · exact q
  · exact r
  · exact s
  · exact t

/-- Repeating background in increasing order from site 0 modulo 4. -/
def background (c : Bool) : Row := fun i =>
  if i%4 = 1 then true else if i%4 = 3 then false else c

/-- The four cells 1110 immediately precede A110B. For c = true they
are already part of the periodic background. -/
def marker (c : Bool) : Row := fun i =>
  if -4 ≤ i then decide (i ≠ -1) else background c i

def Prefix (x : Row) (c : Bool) : Prop := ∀ i < 0, x i = marker c i

theorem Prefix.command (h : Prefix x c) : Command x c := by
  constructor <;> rw [h _ (by decide)] <;> rfl

private theorem periodic (v : Bool) (i : Int) : turn (background v) i = background v i := by
  have shift (j k : Int) : background v (j-k) = background v (j%4-k) := by
    unfold background
    rw [show (j-k)%4 = (j%4-k)%4 by omega]
  have shift' (j k : Int) : background v (j+k) = background v (j%4+k) := by
    unfold background
    rw [show (j+k)%4 = (j%4+k)%4 by omega]
  have same : background v i = background v (i%4) := by simpa using shift i 0
  have table (s : Bool) (r : Fin 4) : turn (background s) r.val = background s r.val := by
    decide +revert +kernel
  let r : Fin 4 := ⟨(i%4).toNat,by omega⟩
  have k := table v r
  rw [show (↑r.val : Int) = i%4 by change (↑(i%4).toNat : Int) = i%4; omega] at k
  rw [expand,shift i 6,shift i 5,shift i 4,shift i 3,shift i 2,shift i 1,
    shift' i 1,shift' i 2,same,← expand,k]

private def extend (v r s : Bool) : Row :=
  fun i => if i < 0 then marker v i else if i = 0 then r else s

private theorem edge (v r s : Bool) (n : Fin 6) :
    turn (extend v r s) (↑n.val-6) = marker v (↑n.val-6) := by
  decide +revert +kernel

/-- Both choices of control sustain their own prefix forever. -/
theorem Prefix.next (h : Prefix x c) : Prefix (turn x) c := by
  intro i hi
  by_cases far : i ≤ -7
  · have match_bg (j : Int) (hj : j ≤ -5) : x j = background c j := by
      rw [h j (by omega), marker, if_neg (by omega)]
    rw [expand, match_bg _ (by omega), match_bg _ (by omega), match_bg _ (by omega),
      match_bg _ (by omega), match_bg _ (by omega), match_bg _ (by omega),
      match_bg _ (by omega), match_bg _ (by omega), match_bg _ (by omega),
      ← expand,periodic,marker,if_neg (by omega)]
  let r : Fin 6 := ⟨(i+6).toNat, by omega⟩
  have z := edge c (x 0) (x 1) r
  rw [show (↑r.val : Int)-6 = i by change (↑(i+6).toNat : Int)-6 = i; omega] at z
  have match_end (j : Int) (hj : j ≤ 1) : x j = extend c (x 0) (x 1) j := by
    unfold extend
    split
    · exact h _ (by omega)
    split
    · congr 1 <;> omega
    · congr 1 <;> omega
  rw [← z,expand,expand]
  congr 1 <;> apply match_end <;> omega

abbrev Pair := Bool × Bool

def act (c : Bool) (z : Pair) : Pair := (z.1 ^^ !c, z.2 ^^ !z.1)

def iterate (c : Bool) (z : Pair) : Nat → Pair
  | 0 => z
  | n+1 => act c (iterate c z n)

/-- The same row carries the register at all checkpoint times. The
unobserved right wake need not satisfy any invariant. -/
theorem orbit (h : Prefix x c) (p : Register x a b) (n : Nat) :
    Prefix (frame x n) c ∧ Register (frame x n)
      (iterate c (a,b) n).1 (iterate c (a,b) n).2 := by
  induction n with
  | zero => rw [frame_zero,iterate]; exact ⟨h,p⟩
  | succ n ih =>
    rw [frame_succ,iterate]
    exact ⟨ih.1.next, ih.2.act ih.1.command⟩

def number (z : Pair) := z.1.toNat + 2*z.2.toNat

/-- Unsigned A + 2B decrements modulo four in the 0100 mode. -/
theorem arithmetic (a b : Bool) (n : Nat) :
    number (iterate false (a,b) n) = (number (a,b) + 3*n)%4 := by
  have small (u v : Bool) : number (u,v) < 4 := by decide +revert
  have decr (u v : Bool) : number (act false (u,v)) = (number (u,v)+3)%4 := by
    decide +revert
  induction n with
  | zero => simp [iterate,Nat.mod_eq_of_lt (small a b)]
  | succ n ih =>
    rw [iterate,decr (iterate false (a,b) n).1 (iterate false (a,b) n).2]
    change (number (iterate false (a,b) n)+3)%4 = _
    rw [ih]
    omega

/-- Physical reads at every checkpoint on an ordinary orbit. -/
theorem counter (h : Prefix x false) (p : Register x a b) (n : Nat) :
    (run x (4*n) (-2*n)).toNat + 2*(run x (4*n) (4-2*n)).toNat =
      (a.toNat + 2*b.toNat + 3*n)%4 := by
  have r := (orbit h p n).2
  have i := r.low
  have j := r.high
  rw [frame,show (0 : Int)-2*n = -2*n by omega] at i
  rw [frame] at j
  rw [i,j]
  exact arithmetic a b n

/-- With the 1110 mode the low bit controls a reversible high-bit flip. -/
theorem controlled (h : Prefix x true) (p : Register x a b) (n : Nat) :
    Register (frame x (2*n)) a b ∧ Register (frame x (2*n+1)) a (b ^^ !a) := by
  have even : iterate true (a,b) (2*n) = (a,b) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ,iterate,iterate,ih]
      cases a <;> cases b <;> rfl
  have e := (orbit h p (2*n)).2
  have o := (orbit h p (2*n+1)).2
  rw [even] at e
  rw [iterate,even] at o
  simpa [act] using And.intro e o

/-- A controlled experiment replaces just one physical cell. -/
def edit (x : Row) (j : Int) (v : Bool) : Row := fun i => if i = j then v else x i

theorem Prefix.edit {i : Int} (h : Prefix x c) (hi : 0 ≤ i) (v : Bool) :
    Prefix (MovingCounter.edit x i v) c := by
  intro j hj
  rw [MovingCounter.edit,if_neg (by omega),h _ hj]

theorem Register.edit_low (p : Register x a b) (v : Bool) : Register (edit x 0 v) v b := by
  constructor <;> simp [edit,p.at1,p.at2,p.at3,p.high]

theorem Register.edit_high (p : Register x a b) (v : Bool) : Register (edit x 4 v) a v := by
  constructor <;> simp [edit,p.at1,p.at2,p.at3,p.low]

/-- Flipping the low cell alone changes *both* following samples. Flipping
the high cell alone changes just its own next sample. Each copy has the
same prefix and can itself be used in the orbit theorem. -/
theorem response (h : Prefix x c) (p : Register x a b) :
    Register (turn (edit x 0 (!a))) (!(a ^^ !c)) (!(b ^^ !a)) ∧
    Register (turn (edit x 4 (!b))) (a ^^ !c) (!(b ^^ !a)) := by
  have i := (p.edit_low (!a)).act (h.edit (i:=0) (by decide) (!a)).command
  have j := (p.edit_high (!b)).act (h.edit (i:=4) (by decide) (!b)).command
  cases a <;> cases b <;> cases c <;> exact ⟨i,j⟩

def seed (c a b : Bool) : Row := fun i =>
  if i < 0 then marker c i else if i = 0 then a else if i = 4 then b else decide (i < 3)

theorem initialized (c a b : Bool) : Prefix (seed c a b) c ∧ Register (seed c a b) a b := by
  refine ⟨?_,by constructor <;> rfl⟩
  intro i hi
  rw [seed,if_pos hi]

/-! Finite mixed programs. Index k refers to site -1-k, so the mode
bits for the next operation are exposed after inverting one group of
four ticks. Each extra command consumes six initial cells. -/

private structure History where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool
  g : Bool
  h : Bool

private def History.push (p : History) (v : Bool) : History :=
  ⟨v ^^ four false p.a p.b p.c p.d p.e p.f p.g p.h,
    p.a, p.b, p.c, p.d, p.e, p.f, p.g⟩

private def back (c : Bool) (w : Nat → Bool) : Nat → History
  | 0 => ⟨c,false,true,true,true,false,false,false⟩
  | k+1 => (back c w k).push (w k)

def undo (c : Bool) (w : Nat → Bool) (k : Nat) := (back c w k).f

private theorem solve (p : History) (y : Bool) :
    four (p.push y).a p.a p.b p.c p.d p.e p.f p.g p.h = y := by
  have cancel (a b c d e f g h y : Bool) :
      four (y ^^ four false a b c d e f g h) a b c d e f g h = y := by
    decide +revert +kernel
  exact cancel _ _ _ _ _ _ _ _ _

private theorem undo_spec (c : Bool) (w : Nat → Bool) (k : Nat) :
    let u := undo c w
    four (u (k+6)) (u (k+5)) (u (k+4)) (u (k+3)) (u (k+2)) (u (k+1)) (u k)
      (u (k-1)) (u (k-2)) = w k := by
  have h := solve (back c w k) (w k)
  cases k with
  | zero => exact h
  | succ k => cases k <;> exact h

def program : List Bool → Nat → Bool
  | [] => fun _ => false
  | c::cs => undo c (program cs)

def Compiled (x : Row) (cs : List Bool) :=
  ∀ k < 6*cs.length, x (-1-k) = program cs k

variable {cs : List Bool}

theorem Compiled.command (h : Compiled x (c::cs)) : Command x c := by
  unfold Compiled at h
  rw [List.length_cons] at h
  exact ⟨h 5 (by omega), h 4 (by omega), h 3 (by omega), h 2 (by omega),
    h 1 (by omega), h 0 (by omega)⟩

/-- The last two outputs of the command prefix ignore the register.
Consequently the inverse can use dummy bits at those positions. -/
private theorem masked (u : Command x c) (k : Nat) :
    turn x (-1-k) =
      four (x (-1-k-6)) (x (-1-k-5)) (x (-1-k-4)) (x (-1-k-3)) (x (-1-k-2))
        (x (-1-k-1)) (x (-1-k)) (x (-1-↑(k-1))) (x (-1-↑(k-2))) := by
  rw [expand]
  have first (a b r s : Bool) :
      four a b false true true true false r s = four a b false true true true false false false := by
    decide +revert +kernel
  have second (a b c r : Bool) :
      four a b c false true true true false r = four a b c false true true true false false := by
    decide +revert +kernel
  rcases k with _|_|k
  · change four (x (-7)) (x (-6)) (x (-5)) (x (-4)) (x (-3)) (x (-2)) (x (-1)) (x 0) (x 1) =
      four (x (-7)) (x (-6)) (x (-5)) (x (-4)) (x (-3)) (x (-2)) (x (-1)) (x (-1)) (x (-1))
    rw [u.at5,u.at4,u.at3,u.at2,u.at1,first]
  · change four (x (-8)) (x (-7)) (x (-6)) (x (-5)) (x (-4)) (x (-3)) (x (-2)) (x (-1)) (x 0) =
      four (x (-8)) (x (-7)) (x (-6)) (x (-5)) (x (-4)) (x (-3)) (x (-2)) (x (-1)) (x (-1))
    rw [u.at5,u.at4,u.at3,u.at2,u.at1,second]
  · congr 2 <;> omega

theorem Compiled.next (h : Compiled x (c::cs)) : Compiled (turn x) cs := by
  intro k hk
  rw [masked h.command]
  apply Eq.trans _ (undo_spec c (program cs) k)
  have eq (i : Int) (j : Nat) (bound : j ≤ k+6) (pos : i = -1-j) :
      x i = undo c (program cs) j := by
    rw [pos]
    exact h _ (by rw [List.length_cons]; omega)
  congr 1 <;> apply eq <;> omega

def execute (cs : List Bool) (z : Pair) := cs.foldl (fun p c => act c p) z

private theorem frames (x : Row) (n : Nat) :
    frame x (n+1) = frame (turn x) n := by
  induction n with
  | zero => rw [frame_succ,frame_zero,frame_zero]
  | succ n ih => rw [frame_succ,ih,← frame_succ]

/-- All finite mixtures compose, including at intermediate checkpoints.
The encoded program is independent of the two starting bits. -/
theorem split (cs ds : List Bool) (h : Compiled x (cs++ds)) (p : Register x a b) :
    Compiled (frame x cs.length) ds ∧ Register (frame x cs.length)
      (execute cs (a,b)).1 (execute cs (a,b)).2 := by
  induction cs generalizing x a b with
  | nil => simpa [frame_zero,execute] using And.intro h p
  | cons c cs ih =>
    rw [List.cons_append] at h
    rw [List.length_cons,frames]
    exact ih h.next (p.act h.command)

def encode (cs : List Bool) (a b : Bool) : Row := fun i =>
  if i < 0 then
    if (-1-i).toNat < 6*cs.length then program cs (-1-i).toNat else false
  else if i = 0 then a else if i = 4 then b else decide (i < 3)

theorem prepared (cs : List Bool) (a b : Bool) :
    Compiled (encode cs a b) cs ∧ Register (encode cs a b) a b := by
  refine ⟨?_, by constructor <;> rfl⟩
  intro k hk
  rw [encode, if_pos (by omega), show (-1-(-1-(k:Int))).toNat = k by omega, if_pos hk]

theorem finite (cs : List Bool) (a b : Bool) (i : Int)
    (out : i < -6*(cs.length:Int) ∨ 4 < i) : encode cs a b i = false := by
  unfold encode
  split
  · rw [if_neg (by omega)]
  · rw [if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]

theorem program_result (cs : List Bool) (a b : Bool) :
    Register (frame (encode cs a b) cs.length) (execute cs (a,b)).1 (execute cs (a,b)).2 := by
  obtain ⟨h,p⟩ := prepared cs a b
  exact (split cs [] (by simpa using h) p).2

/-! The same physical cell is used as an XOR scratch bit and is
read again two ticks later to form the new high register bit. -/

private theorem two_eq (x : Row) (i : Int) :
    run x 2 i = two (x (i-2)) (x (i-1)) (x i) (x (i+1)) (x (i+2)) := by
  simp only [run,step,two]
  congr 3 <;> omega

private theorem middle (p : Register x a b) (u : Command x c) :
    run x 2 (-2) = !a ∧ run x 2 (-1) = true ∧ run x 2 0 = a ∧
    run x 2 1 = a ∧ run x 2 2 = (a ^^ b) ∧ run x 2 3 = true := by
  have table (s t v : Bool) :
      two true true true false s = !s ∧
      two true true false s true = true ∧
      two true false s true true = s ∧
      two false s true true false = s ∧
      two s true true false t = (s ^^ t) ∧
      two true true false t v = true := by
    decide +revert
  simp only [two_eq,Int.reduceSub,Int.reduceAdd,u.at4,u.at3,u.at2,u.at1,
      p.low,p.at1,p.at2,p.at3,p.high]
  exact table a b (x 5)

theorem scratch (p : Register x a b) (u : Command x c) :
    run x 2 2 = (a ^^ b) ∧ run x 4 2 = !(a ^^ b) := by
  refine ⟨(middle p u).2.2.2.2.1, ?_⟩
  have h := (p.act u).high
  change run x 4 2 = _ at h
  rw [h]
  cases a <;> cases b <;> rfl

def change (x : Row) (v : Bool) : Row := fun i => run (edit (run x 2) 2 v) 2 (i-2)

theorem change_left (x : Row) (v : Bool) (i : Int) (hi : i ≤ 1) :
    change x v i = turn x i := by
  unfold change turn
  rw [show 4 = 2+2 by decide,run_add]
  apply light_cone
  intro j _ r
  rw [edit,if_neg (by omega)]

/-- A substituted scratch bit v is read back at the very same site as
!v. The low register, command prefix and separator are all preserved.
This applies to an isolated intervention in any chosen round. -/
theorem change_register (p : Register x a b) (u : Command x c) (v : Bool) :
    Register (change x v) (a ^^ !c) (!v) := by
  have eq := p.act u
  obtain ⟨r,s,t,w,_,z⟩ := middle p u
  have table (j k m : Bool) :
      two (!j) true j j k = true ∧ two true j j k true = false ∧
      two j j k true m = !k := by decide +revert
  have f := table a v (run x 2 4)
  constructor
  · rw [change_left _ _ _ (by decide),eq.low]
  · rw [change_left _ _ _ (by decide),eq.at1]
  · simpa only [change,two_eq (edit (run x 2) 2 v),Int.reduceSub,Int.reduceAdd,edit,
      Int.reduceEq,if_true,if_false,r,s,t,w,z] using f.1
  · simpa only [change,two_eq (edit (run x 2) 2 v),Int.reduceSub,Int.reduceAdd,edit,
      Int.reduceEq,if_true,if_false,r,s,t,w,z] using f.2.1
  · simpa only [change,two_eq (edit (run x 2) 2 v),Int.reduceSub,Int.reduceAdd,edit,
      Int.reduceEq,if_true,if_false,r,s,t,w,z] using f.2.2

theorem Prefix.change (h : Prefix x c) (v : Bool) : Prefix (MovingCounter.change x v) c := by
  intro i hi
  rw [change_left _ _ _ (by omega),h.next i hi]

/-! Exact power of finite instruction mixtures on the final pair. -/

def effect (u v w a b : Bool) : Pair := (a ^^ u, b ^^ (if a then v else w))

theorem normal (cs : List Bool) :
    ∃ u v w, ∀ a b, execute cs (a,b) = effect u v w a b := by
  induction cs with
  | nil => exact ⟨false,false,false,by decide⟩
  | cons c cs ih =>
    obtain ⟨u,v,w,h⟩ := ih
    refine ⟨u ^^ !c,if c then v else w,!(if c then w else v),?_⟩
    intro a b
    change execute cs (a ^^ !c, b ^^ !a) = _
    rw [h]
    cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> cases w <;> rfl

def short (u v w : Bool) : List Bool :=
  match u,v,w with
  | false,false,false => []
  | false,false,true => [true]
  | false,true,false => [false,false,true]
  | false,true,true => [false,false]
  | true,false,false => [true,false]
  | true,false,true => [false]
  | true,true,false => [false,false,false]
  | true,true,true => [false,true]

theorem realize (u v w : Bool) : (short u v w).length ≤ 3 ∧
    ∀ a b, execute (short u v w) (a,b) = effect u v w a b := by
  decide +revert

theorem distinct (u v w r s t : Bool)
    (h : ∀ a b, effect u v w a b = effect r s t a b) : u = r ∧ v = s ∧ w = t := by
  have h₀ := h false false
  have h₁ := h true false
  simp [effect] at h₀ h₁
  exact ⟨h₀.1,h₁.2,h₀.2⟩

theorem injective (cs : List Bool) (z z' : Pair) (h : execute cs z = execute cs z') :
    z = z' := by
  obtain ⟨a,b⟩ := z
  obtain ⟨r,s⟩ := z'
  obtain ⟨u,v,w,spec⟩ := normal cs
  rw [spec,spec] at h
  simp only [effect, Prod.mk.injEq, Bool.xor_left_inj] at h
  obtain ⟨rfl,h⟩ := h
  simp_all

/-- The XOR scratch bit and its later inverse are read from the same
physical cell at every round, without restarting the row. -/
theorem scratch_orbit (h : Prefix x c) (p : Register x a b) (n : Nat) :
    let z := iterate c (a,b) n
    run x (4*n+2) (2-2*n) = (z.1 ^^ z.2) ∧
    run x (4*n+4) (2-2*n) = !(z.1 ^^ z.2) := by
  obtain ⟨pref,reg⟩ := orbit h p n
  have ok := scratch reg pref.command
  unfold frame at ok
  rw [translate,translate] at ok
  rw [run_add,run_add]
  exact ok

/-!
Three-bit extension. The independent input cells are A, B and !D in
A1B100(!D)100000. After eight ticks a nine-cell word exposes the three
bits directly at offsets 0,4,8. Its two low-order sites follow the
controlled mode above. The third bit toggles exactly when A and B differ.
-/
namespace Three

abbrev State := Bool × Bool × Bool

def next (s : State) : State :=
  (s.1, s.2.1 ^^ !s.1, s.2.2 ^^ (s.1 ^^ s.2.1))

def trajectory (s : State) : Nat → State
  | 0 => s
  | n+1 => next (trajectory s n)

theorem reversible (s t : State) (h : next s = next t) : s = t := by
  obtain ⟨a,b,d⟩ := s
  obtain ⟨u,v,w⟩ := t
  simp only [next,Prod.mk.injEq] at h
  obtain ⟨rfl,h,j⟩ := h
  simp only [Bool.xor_left_inj] at h
  subst v
  simp_all

/-- When A is zero the other two bits count upwards. When A is one
the pair instead executes the controlled flip. -/
theorem modes (b d : Bool) :
    number (next (false,b,d)).2 = (number (b,d)+1)%4 ∧
    next (true,b,d) = (true,b,d ^^ !b) := by
  decide +revert

/-- Ten fixed cells complete the startup pattern. Only sites 0, 2 and 6
depend on the input. -/
def input (s : State) : Row := fun i =>
  if i < 0 then marker true i else if i = 0 then s.1 else if i = 2 then s.2.1
  else if i = 6 then !s.2.2 else decide (i = 1 ∨ i = 3 ∨ i = 7)

/-- The continuation beginning at site 13 is completely unrestricted. -/
def Starts (x : Row) (s : State) := ∀ i ≤ 12, x i = input s i

theorem starts (s : State) : Starts (input s) s := fun _ _ => rfl

/-- A110B followed by three guard bits and D. -/
def packet (s : State) : Row := fun i =>
  let a := s.1
  let b := s.2.1
  let d := s.2.2
  if i < 0 then marker true i else
  if i = 0 then a else if i = 4 then b else
  if i = 5 then a || !b else
  if i = 6 then a || (!b && !d) else
  if i = 7 then (if a then b && d else !b) else
  if i = 8 then d else decide (i < 3)

def Ready (x : Row) (s : State) := ∀ i ≤ 8, x i = packet s i

variable {s : State}

private theorem load_table (a b d : Bool) (i : Fin 9) :
    frame (input (a,b,d)) 2 i.val = packet (a,b,d) i.val := by
  decide +revert +kernel

private def sample (s : State) (u v : Bool) : Row := fun i =>
  if i ≤ 8 then packet s i else if i = 9 then u else v

private theorem step_table (a b d u v : Bool) (i : Fin 9) :
    turn (sample (a,b,d) u v) i.val = packet (next (a,b,d)) i.val := by
  decide +revert +kernel

theorem Starts.prefix (h : Starts x s) : Prefix x true := by
  intro i hi
  rw [h _ (by omega),input,if_pos hi]

theorem Ready.prefix (h : Ready x s) : Prefix x true := by
  intro i hi
  rw [h _ (by omega),packet]
  simp [hi]

theorem Starts.load (h : Starts x s) : Ready (frame x 2) s := by
  intro i hi
  by_cases left : i < 0
  · have p := h.prefix.next.next
    rw [show 2 = 0+1+1 by decide,frame_succ,frame_succ,frame_zero,p i left,packet]
    simp [left]
  let r : Fin 9 := ⟨i.toNat,by omega⟩
  have check : frame (input s) 2 i = packet s i := by
    have e := load_table s.1 s.2.1 s.2.2 r
    rw [show (↑r.val : Int) = i by change (i.toNat : Int) = i; omega] at e
    exact e
  rw [← check,frame,frame]
  apply light_cone
  intro j _ hj
  exact h j (by omega)

theorem Ready.close (h : Ready x s) : Ready (turn x) (next s) := by
  intro i hi
  by_cases left : i < 0
  · rw [h.prefix.next i left,packet]
    simp [left]
  let r : Fin 9 := ⟨i.toNat,by omega⟩
  have check : turn (sample s (x 9) (x 10)) i = packet (next s) i := by
    have e := step_table s.1 s.2.1 s.2.2 (x 9) (x 10) r
    rw [show (↑r.val : Int) = i by change (i.toNat : Int) = i; omega] at e
    exact e
  rw [← check,turn,turn]
  apply light_cone
  intro j _ hj
  unfold sample
  split
  · exact h _ (by omega)
  split <;> congr 1 <;> omega

theorem orbit (h : Starts x s) (n : Nat) :
    Ready (frame x (2+n)) (trajectory s n) := by
  induction n with
  | zero => exact h.load
  | succ n ih =>
    rw [← Nat.add_assoc,frame_succ,trajectory]
    exact ih.close

/-- Actual cell values at one checkpoint, in order A, B, D. -/
def read (x : Row) (n : Nat) : State :=
  (run x (8+4*n) (-4-2*n), run x (8+4*n) (-2*n), run x (8+4*n) (4-2*n))

theorem readout (h : Starts x s) (n : Nat) : read x n = trajectory s n := by
  have p := orbit h n
  have a := p 0 (by decide)
  have b := p 4 (by decide)
  have d := p 8 (by decide)
  unfold read
  rw [show 8+4*n = 4*(2+n) by omega,
    show -4-2*(n:Int) = 0-2*↑(2+n) by omega,
    show -2*(n:Int) = 4-2*↑(2+n) by omega,
    show 4-2*(n:Int) = 8-2*↑(2+n) by omega]
  exact Prod.ext a (Prod.ext b d)

/-- The A = 0 branch increments the exposed two-bit quantity modulo four
at every round after the initial eight ticks. -/
theorem count {d : Bool} (h : Starts x (false,b,d)) (n : Nat) :
    (read x n).1 = false ∧ number (read x n).2 = (number (b,d)+n)%4 := by
  rw [readout h]
  induction n with
  | zero =>
    have small (u v : Bool) : number (u,v) < 4 := by decide +revert
    exact ⟨rfl, (Nat.mod_eq_of_lt (small b d)).symm⟩
  | succ n ih =>
    generalize e : trajectory (false,b,d) n = z at ih
    obtain ⟨a',b',d'⟩ := z
    obtain ⟨ha,hv⟩ := ih
    change a' = false at ha
    subst a'
    rw [trajectory]
    rw [e]
    refine ⟨rfl, ?_⟩
    rw [(modes b' d').1]
    change number (b',d') = _ at hv
    rw [hv]
    omega

/-- A single-site change at startup suffices to set any one of the
three inputs, independent of all other sites, including the right wake. -/
theorem Starts.adjust {d : Bool} (h : Starts x (a,b,d)) (v : Bool) :
    Starts (edit x 0 v) (v,b,d) ∧ Starts (edit x 2 v) (a,v,d) ∧
    Starts (edit x 6 (!v)) (a,b,v) := by
  refine ⟨?_,?_,?_⟩ <;> intro i hi <;> rw [edit,h _ hi] <;> split
  · subst i; rfl
  · simp only [input,if_neg ‹¬i = 0›]
  · subst i; rfl
  · simp only [input,if_neg ‹¬i = 2›]
  · subst i; rfl
  · simp only [input,if_neg ‹¬i = 6›]

theorem persistent (s t : State) (h : s ≠ t) (n : Nat) :
    read (input s) n ≠ read (input t) n := by
  rw [readout (starts s),readout (starts t)]
  induction n with
  | zero => exact h
  | succ n ih => exact fun eq => ih (reversible _ _ eq)

end Three

/-!
A separate seven-site code has a nonlinear transition. The raw input
A1B0D010000 loads in eight ticks on a periodic 0100 background. Every
four ticks thereafter applies Toffoli to the encoded triple. The two
controls are fixed throughout the run. This is one repeated operation,
without a construction routing independent gates to each other.
-/
namespace Toffoli

abbrev State := Three.State

def gate (s : State) : State :=
  (s.1, s.2.1, s.2.2 ^^ (s.1 && s.2.1))

theorem involution (s : State) : gate (gate s) = s := by
  obtain ⟨a,b,d⟩ := s
  cases a <;> cases b <;> cases d <;> rfl

def input (s : State) : Row := fun i =>
  if i < 0 then background false i else if i = 0 then s.1 else if i = 2 then s.2.1
  else if i = 4 then s.2.2 else decide (i = 1 ∨ i = 6)

/-- Only sites 0, 2 and 4 of the eleven-site startup word vary. -/
def Starts (x : Row) (s : State) := ∀ i ≤ 10, x i = input s i

theorem starts (s : State) : Starts (input s) s := fun _ _ => rfl

theorem Starts.adjust {d : Bool} (h : Starts x (a,b,d)) (v : Bool) :
    Starts (edit x 0 v) (v,b,d) ∧ Starts (edit x 2 v) (a,v,d) ∧
    Starts (edit x 4 v) (a,b,v) := by
  refine ⟨?_,?_,?_⟩ <;> intro i hi <;> rw [edit,h _ hi] <;> split
  · subst i; rfl
  · simp only [input,if_neg ‹¬i = 0›]
  · subst i; rfl
  · simp only [input,if_neg ‹¬i = 2›]
  · subst i; rfl
  · simp only [input,if_neg ‹¬i = 4›]

/-- In order 000 through 111, the packet words are 0100001, 0100101,
0100000, 0100111, 1011010, 1011001, 1110011, 1110111. -/
def packet (s : State) : Row := fun i =>
  let a := s.1
  let b := s.2.1
  let d := s.2.2
  let q := a && !b
  let r := if a then b || !d else b && d
  if i < 0 then background false i else
  if i = 0 ∨ i = 2 then a else if i = 1 then !q else if i = 3 then q else
  if i = 4 then d && !q else if i = 5 then r else !(r ^^ b)

def Ready (x : Row) (s : State) := ∀ i ≤ 6, x i = packet s i

/-- Read four cells, using the same decoder at all checkpoints. -/
def decode (x : Row) : State :=
  (x 0, !(x 5 ^^ x 6), x 4 || (x 0 && !(x 5)))

variable {s : State}

theorem Ready.decode (h : Ready x s) : Toffoli.decode x = s := by
  have check (u v w : Bool) : Toffoli.decode (packet (u,v,w)) = (u,v,w) := by
    decide +revert
  rw [Toffoli.decode,h 0 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide)]
  exact check s.1 s.2.1 s.2.2

private theorem load_table (a b d : Bool) (i : Fin 11) :
    frame (input (a,b,d)) 2 (↑i.val-4) = packet (a,b,d) (↑i.val-4) := by
  decide +revert +kernel

private def sample (s : State) (u v : Bool) : Row := fun i =>
  if i ≤ 6 then packet s i else if i = 7 then u else v

private theorem step_table (a b d u v : Bool) (i : Fin 9) :
    turn (sample (a,b,d) u v) (↑i.val-2) = packet (gate (a,b,d)) (↑i.val-2) := by
  decide +revert +kernel

theorem Starts.load (h : Starts x s) : Ready (frame x 2) s := by
  intro i hi
  by_cases far : i < -4
  · have same : turn (background false) = background false := funext (periodic false)
    have eq : frame (background false) 2 = background false := by
      rw [show 2 = 0+1+1 by decide,frame_succ,frame_succ,frame_zero,same,same]
    have ok : frame x 2 i = frame (background false) 2 i := by
      unfold frame
      apply light_cone
      intro j _ hj
      rw [h _ (by omega),input,if_pos (by omega)]
    rw [ok,eq]
    simp [packet, show i < 0 by omega]
  let r : Fin 11 := ⟨(i+4).toNat,by omega⟩
  have check : frame (input s) 2 i = packet s i := by
    have e := load_table s.1 s.2.1 s.2.2 r
    rw [show (↑r.val : Int)-4 = i by change (↑(i+4).toNat : Int)-4 = i; omega] at e
    exact e
  rw [← check,frame,frame]
  apply light_cone
  intro j _ hj
  exact h j (by omega)

theorem Ready.close (h : Ready x s) : Ready (turn x) (gate s) := by
  intro i hi
  by_cases far : i < -2
  · have ok : turn x i = turn (background false) i := by
      unfold turn
      apply light_cone
      intro j _ hj
      rw [h _ (by omega)]
      simp [packet, show j < 0 by omega]
    rw [ok,periodic]
    simp [packet, show i < 0 by omega]
  let r : Fin 9 := ⟨(i+2).toNat,by omega⟩
  have check : turn (sample s (x 7) (x 8)) i = packet (gate s) i := by
    have e := step_table s.1 s.2.1 s.2.2 (x 7) (x 8) r
    rw [show (↑r.val : Int)-2 = i by change (↑(i+2).toNat : Int)-2 = i; omega] at e
    exact e
  rw [← check,turn,turn]
  apply light_cone
  intro j _ hj
  unfold sample
  split
  · exact h _ (by omega)
  split <;> congr 1 <;> omega

theorem orbit (h : Starts x s) (n : Nat) :
    Ready (frame x (2+2*n)) s ∧ Ready (frame x (2+2*n+1)) (gate s) := by
  have even : Ready (frame x (2+2*n)) s := by
    induction n with
    | zero => exact h.load
    | succ n ih =>
      have ok := ih.close.close
      rw [involution] at ok
      rw [show 2+2*(n+1) = 2+2*n+1+1 by omega,frame_succ,frame_succ]
      exact ok
  exact ⟨even, by rw [frame_succ]; exact even.close⟩

theorem readout (h : Starts x s) (n : Nat) :
    decode (frame x (2+2*n)) = s ∧ decode (frame x (2+2*n+1)) = gate s :=
  ⟨(orbit h n).1.decode, (orbit h n).2.decode⟩

/-- Set the target bit to zero. One physical site in each packet
alternates between zero and A AND B, with no decoding at all. -/
theorem conjunction (h : Starts x (a,b,false)) (n : Nat) :
    run x (8+8*n) (-4*n) = false ∧
    run x (12+8*n) (-2-4*n) = (a && b) := by
  obtain ⟨p,q⟩ := orbit h n
  have r := p 4 (by decide)
  have t := q 4 (by decide)
  unfold frame at r t
  rw [show 4*(2+2*n) = 8+8*n by omega,show 4-2*↑(2+2*n) = -4*(n:Int) by omega] at r
  rw [show 4*(2+2*n+1) = 12+8*n by omega,show 4-2*↑(2+2*n+1) = -2-4*(n:Int) by omega] at t
  rw [r,t]
  cases a <;> cases b <;> decide

end Toffoli

/-- Two ticks into each round, an ordinary half-adder is visible in
the three-bit packet. Read both sites relative to the old packet start. -/
theorem Three.Ready.halfAdder {s : Three.State} (h : Three.Ready x s) :
    run x 2 2 = (s.1 ^^ s.2.1) ∧ run x 2 5 = (s.1 && s.2.1) := by
  have table (u v w : Bool) :
      run (Three.packet (u,v,w)) 2 2 = (u ^^ v) ∧
      run (Three.packet (u,v,w)) 2 5 = (u && v) := by decide +revert +kernel
  have eq (j : Int) (hj : j ≤ 5) : run x 2 j = run (Three.packet s) 2 j := by
    apply light_cone
    intro i _ hi
    exact h i (by omega)
  rw [eq 2 (by decide),eq 5 (by decide)]
  exact table s.1 s.2.1 s.2.2

/-- The conjunction is visible at offset 1 after two ticks for either
target value, without the final decoder. -/
theorem Toffoli.Ready.scratch {s : Toffoli.State} (h : Toffoli.Ready x s) :
    run x 2 1 = (s.1 && s.2.1) := by
  have table (u v w : Bool) :
      run (Toffoli.packet (u,v,w)) 2 1 = (u && v) := by decide +revert +kernel
  apply Eq.trans _ (table s.1 s.2.1 s.2.2)
  apply light_cone
  intro i _ hi
  exact h i (by omega)

end Rule30.MovingCounter
