import Rule30.Packet
import Rule30.Locality

/-!
Compile left prefixes for variable-duration reversible packet operations.
The proof uses exact finite cones, with two distinct checks. A transition
check covers every right continuation. A separate check proves that the
cells to the left can be prepared independently of the packet contents.
-/
namespace Rule30.Routing
open Rule30.Packet Rule30.Plan.Packed

/-- A command consumes width sites on the left. Its packet starts at
offset ticks - width afterwards. The auxiliary time cut certifies that
the command protects all upcoming instructions from the data. -/
structure Op where
  ticks : Nat
  width : Nat
  bits : Nat
  cut : Nat

namespace Op
def reach (o : Op) := 2*o.ticks-o.width
def extra (o : Op) := 2*o.cut-o.width

def turn (o : Op) (x : Row) : Row := fun i => run x o.ticks (i+o.ticks-o.width)

def Present (o : Op) (x : Row) := Has x (-o.width) o.width o.bits

def guard (o : Op) (a b : Nat) : Bool :=
  agree o.reach (evolve (join 1 o.extra a (join 1 o.width o.bits b)) o.cut)
    (evolve (join 1 o.extra a o.bits) o.cut)

def gate (o : Op) (n input output b : Nat) : Bool :=
  agree n (evolve (join 1 o.width o.bits (join 1 n input b)) o.ticks) output

structure Safe (o : Op) : Prop where
  early : o.cut ≤ o.ticks
  covers : o.width ≤ 2*o.cut
  table : ∀ a : Fin (2^o.extra), ∀ b : Fin (2^o.reach), o.guard a.val b.val = true

variable {o : Op} {x : Row}

private theorem packed (x : Row) (j : Int) (n : Nat) :
    Has x j n (pack (fun i => x (j+i)) n) := by
  intro i hi
  simp [pack_bit, hi]

theorem act (safe : o.Safe) (cmd : o.Present x) {n u v : Nat} (input : Has x 0 n u)
    (test : ∀ b : Fin (2^o.reach), o.gate n u v b.val = true) :
    Has (o.turn x) 0 n v := by
  have ht := safe.early
  have hw := safe.covers
  let tail (i : Nat) := x (0 + ↑n + i)
  have more := input.append (packed x (0+n) o.reach)
  have all := Has.append cmd (j := -(o.width:Int)) (by
    rw [show -(o.width:Int)+o.width = 0 by omega]
    exact more : Has x (-(o.width:Int)+o.width) (n+o.reach)
      (join 1 n u (pack tail o.reach)))
  have result := (all.after (m:=n) o.ticks (by unfold reach; omega)).replace
    (m:=n) (b:=v) (by omega) (test ⟨pack tail o.reach,pack_lt _ _⟩)
  intro i hi
  rw [result i hi,turn]
  congr 1
  omega

private theorem near (safe : o.Safe) (cmd : o.Present x) {a : Nat} (bound : a < 2^o.extra)
    (left : Has x (-2*o.cut) o.extra a) :
    Has (run x o.cut) (-o.cut) o.reach (evolve (join 1 o.extra a o.bits) o.cut) := by
  have hw := safe.covers
  let tail (i : Nat) := x (0 + i)
  have side : Has x (-o.width) (o.width+o.reach)
      (join 1 o.width o.bits (pack tail o.reach)) := by
    apply Has.append cmd
    rw [show -(o.width:Int)+o.width = 0 by omega]
    exact packed x 0 _
  have all : Has x (-2*o.cut) (o.extra+(o.width+o.reach))
      (join 1 o.extra a (join 1 o.width o.bits (pack tail o.reach))) := by
    apply left.append
    rw [show -2*(o.cut:Int)+o.extra = -o.width by unfold extra; omega]
    exact side
  have eq := (all.after (m:=o.reach) o.cut (by unfold extra; omega)).replace
    (m:=o.reach) (b:=evolve (join 1 o.extra a o.bits) o.cut) (by omega)
    (safe.table ⟨a,bound⟩ ⟨pack tail o.reach,pack_lt _ _⟩)
  rw [show -2*(o.cut:Int)+o.cut = -o.cut by omega] at eq
  exact eq

/-- The same command sends the same half-line forward on the left,
independent of the entire right continuation. -/
theorem shield (safe : o.Safe) (cmd : o.Present x) {y : Row}
    (same : ∀ i < 0, x i = y i) (j : Int) (hj : j < 0) :
    o.turn x j = o.turn y j := by
  have ht := safe.early
  have hw := safe.covers
  have other : o.Present y := by
    intro i hi
    rw [← same _ (by omega)]
    exact cmd i hi
  unfold turn
  rw [show o.ticks = o.cut+(o.ticks-o.cut) by omega,run_add,run_add]
  apply light_cone
  intro i _ hi
  by_cases far : i < -(o.cut:Int)
  · apply light_cone
    intro k _ hk
    exact same k (by omega)
  let f (i : Nat) := x (-2*o.cut+i)
  have left : Has y (-2*o.cut) o.extra (pack f o.extra) := by
    intro k hk
    rw [← same _ (by unfold extra at hk; omega)]
    exact packed x (-2*o.cut) o.extra k hk
  have k : (i+o.cut).toNat < o.reach := by unfold reach; omega
  have a := near safe cmd (pack_lt f o.extra) (packed x _ _) _ k
  have b := near safe other (pack_lt f o.extra) left _ k
  have eq := a.symm.trans b
  rwa [show -(o.cut:Int)+↑(i+o.cut).toNat = i by omega] at eq

/-- The leftmost cell of any cone appears in the output by XOR. -/
theorem edge (x y : Row) (t : Nat) (j : Int) (same : ∀ i, j-t < i → x i = y i) :
    (run x t j ^^ run y t j) = (x (j-t) ^^ y (j-t)) := by
  induction t generalizing j with
  | zero => simp [run]
  | succ t ih =>
    have eq (p : Int) (hp : j ≤ p) : run x t p = run y t p := by
      apply light_cone
      intro i hi _
      exact same i (by omega)
    rw [run,run,step,step,eq j (by omega),eq (j+1) (by omega)]
    have h := ih (j-1) (fun i hi => same i (by omega))
    rw [show j-1-t = j-↑(t+1) by omega] at h
    rw [← h]
    have cancel (a b c d : Bool) :
        (localRule a c d ^^ localRule b c d) = (a ^^ b) := by decide +revert
    exact cancel _ _ _ _

/-- Starting with the command word, solve for the remaining cells one
at a time from right to left. Input y specifies the next prefix. -/
def fill (o : Op) (y : Row) : Nat → Row
  | 0 => fun i => o.bits.testBit (i+o.width).toNat
  | k+1 =>
    let x := o.fill y k
    let j := -(k:Int)-1
    fun i => if i = j-o.width then x i ^^ o.turn x j ^^ y j else x i

def Pins (x : Row) (n : Nat) (v : Row) := ∀ i : Int, -n ≤ i → i < 0 → x i = v i

theorem fills (o : Op) (y : Row) (n : Nat) :
    o.Present (o.fill y n) ∧ Pins (o.turn (o.fill y n)) n y := by
  induction n with
  | zero =>
    constructor
    · intro i _
      simp [fill,show -(o.width:Int)+i+o.width = i by omega]
    · intro i hi lo; omega
  | succ n ih =>
    let j := -(n:Int)-1
    let x := o.fill y n
    let z := o.fill y (n+1)
    have same (i : Int) (hi : j-o.width < i) : z i = x i := by
      unfold z
      rw [fill]
      exact if_neg (show i ≠ -(n:Int)-1-o.width by unfold j at hi; omega)
    have at_j : o.turn z j = y j := by
      have eq := edge z x o.ticks (j+o.ticks-o.width) (fun i h => same i (by omega))
      rw [show j+o.ticks-o.width-o.ticks = j-o.width by omega] at eq
      have v : z (j-o.width) = (x (j-o.width) ^^ o.turn x j ^^ y j) := by
        simp only [z,fill,j,if_true,x]
      change (o.turn z j ^^ o.turn x j) = _ at eq
      rw [v] at eq
      have cancel (a b c d : Bool) :
          (a ^^ b) = (c ^^ b ^^ d ^^ c) → a = d := by decide +revert
      exact cancel _ _ _ _ eq
    constructor
    · intro i hi
      rw [show o.fill y (n+1) = z by rfl, same _ (by unfold j; omega)]
      exact ih.1 i hi
    · intro i hi lo
      by_cases last : i = j
      · subst i; exact at_j
      have ok : o.turn z i = o.turn x i := by
        unfold turn
        apply light_cone
        intro k hk _
        exact same k (by unfold j; omega)
      exact ok.trans (ih.2 _ (by unfold j at last; omega) lo)

theorem advance (safe : o.Safe) {y : Row} {n : Nat}
    (pins : Pins x (o.width+n) (o.fill y n)) :
    o.Present x ∧ Pins (o.turn x) n y := by
  obtain ⟨cmd,ok⟩ := o.fills y n
  have actual : o.Present x := by
    intro i hi
    rw [pins _ (by omega) (by omega)]
    exact cmd i hi
  refine ⟨actual, ?_⟩
  let z : Row := fun i => if i < 0 then x i else o.fill y n i
  intro i hi lo
  rw [shield safe actual (y:=z) (fun k h => (if_pos h).symm) i lo, ← ok i hi lo]
  unfold turn
  apply light_cone
  intro k hk _
  unfold z
  split
  · exact pins k (by omega) (by omega)
  · rfl

end Op

structure Processor (C S : Type) where
  size : Nat
  word : S → Nat
  op : C → Op
  act : C → S → S

namespace Processor
variable {C S : Type} (p : Processor C S)

structure Valid : Prop where
  safe : ∀ c, (p.op c).Safe
  transition : ∀ c s, ∀ b : Fin (2^(p.op c).reach),
    (p.op c).gate p.size (p.word s) (p.word (p.act c s)) b.val = true

def cells : List C → Nat
  | [] => 0
  | c::cs => (p.op c).width + cells cs

def ticks : List C → Nat
  | [] => 0
  | c::cs => (p.op c).ticks + ticks cs

def code : List C → Row
  | [] => fun _ => false
  | c::cs => (p.op c).fill (code cs) (p.cells cs)

def initial (cs : List C) (s : S) : Row := fun i =>
  if i < 0 then if -p.cells cs ≤ i then p.code cs i else false
  else if i < p.size then (p.word s).testBit i.toNat else false

def result (cs : List C) (s : S) : S := cs.foldl (fun z c => p.act c z) s

def frame (cs : List C) (x : Row) : Row :=
  fun i => run x (p.ticks cs) (i + p.ticks cs - p.cells cs)

def Prepared (x : Row) (cs : List C) (s : S) :=
  Op.Pins x (p.cells cs) (p.code cs) ∧ Has x 0 p.size (p.word s)

theorem finite (cs : List C) (s : S) (i : Int) (out : i < -p.cells cs ∨ p.size ≤ i) :
    p.initial cs s i = false := by
  unfold initial
  split <;> split <;> first | rfl | omega

theorem prepared (cs : List C) (s : S) : p.Prepared (p.initial cs s) cs s := by
  constructor
  · intro i hi lo
    rw [initial,if_pos lo,if_pos hi]
  · intro i hi
    rw [initial,if_neg (by omega),if_pos (by omega)]
    simp

private theorem translated (x : Row) (t : Nat) (i a : Int) :
    run (fun k => x (k+a)) t i = run x t (i+a) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [run,step,ih]
    congr 2 <;> omega

theorem frame_cons (c : C) (cs : List C) (x : Row) :
    p.frame (c::cs) x = p.frame cs ((p.op c).turn x) := by
  funext i
  unfold frame Op.turn
  rw [ticks,cells,run_add]
  simp only [Int.add_sub_assoc]
  rw [translated]
  congr 1
  omega

variable {p} {x : Row} {s : S} {c : C} {cs : List C}

theorem Prepared.next (v : p.Valid) (h : p.Prepared x (c::cs) s) :
    p.Prepared ((p.op c).turn x) cs (p.act c s) := by
  have pins := h.1
  rw [cells,code] at pins
  obtain ⟨command,rest⟩ := Op.advance (v.safe c) pins
  exact ⟨rest,Op.act (v.safe c) command h.2 (v.transition c s)⟩

/-- Every split gives the actual packet and the remaining program.
There is no reset or intervention between commands. -/
theorem split (v : p.Valid) (xs ys : List C) (h : p.Prepared x (xs++ys) s) :
    p.Prepared (p.frame xs x) ys (p.result xs s) := by
  induction xs generalizing x s with
  | nil =>
    have eq : p.frame [] x = x := by funext i; simp [frame,ticks,cells,run]
    simpa [eq,result] using h
  | cons c cs ih =>
    rw [List.cons_append] at h
    rw [frame_cons]
    exact ih (h.next v)

theorem run_program (v : p.Valid) (cs : List C) (s : S) :
    Has (run (p.initial cs s) (p.ticks cs)) (p.ticks cs - (p.cells cs:Int))
      p.size (p.word (p.result cs s)) := by
  have hit := (split v cs [] (x:=p.initial cs s) (s:=s) (by simpa using p.prepared cs s)).2
  intro i hi
  rw [hit i hi,frame]
  congr 1
  omega

end Processor

namespace Triple

abbrev State := Bool × Bool × Bool

/-- Three visible data sites, at positions 0,3,6 in every seven-cell packet.
The low bit of the packed natural is the leftmost site. -/
def word : State → Nat
  | (false,false,false) => 34
  | (false,false,true) => 82
  | (false,true,false) => 58
  | (false,true,true) => 106
  | (true,false,false) => 49
  | (true,false,true) => 65
  | (true,true,false) => 25
  | (true,true,true) => 89

/-- Zero is a conditional rotation or flip. One inverts A and D. -/
def act (c : Bool) (s : State) : State :=
  let (a,b,d) := s
  if c then (!a,b,!d) else
  if a then (a,!d,b) else (a,b,d ^^ !b)

/-- The left to right command strings are 0011110110111100110010 and
0001000011010100. They move the packet seven and five sites left. -/
def op (c : Bool) : Op :=
  if c then ⟨11,16,11016,9⟩ else ⟨15,22,1260988,13⟩

def processor : Processor Bool State := ⟨7,word,op,act⟩

set_option maxHeartbeats 3000000 in
private theorem safety (c : Bool) : (op c).Safe := by
  constructor
  · cases c <;> decide
  · cases c <;> decide
  · cases c <;> decide +kernel

set_option maxHeartbeats 3000000 in
private theorem transition (c : Bool) (s : State) :
    ∀ b : Fin (2^(op c).reach), (op c).gate 7 (word s) (word (act c s)) b.val = true := by
  obtain ⟨a,b,d⟩ := s
  cases c <;> decide +revert +kernel

theorem valid : processor.Valid := ⟨safety,transition⟩

def read (x : Row) (j : Int) : State := (x j,x (j+3),x (j+6))

private theorem visible {x : Row} {j : Int} {s : State} (h : Has x j 7 (word s)) :
    read x j = s := by
  have test (a b d : Bool) :
      ((word (a,b,d)).testBit 0,(word (a,b,d)).testBit 3,(word (a,b,d)).testBit 6) =
      (a,b,d) := by decide +revert
  have e := h 0 (by decide)
  simp only [Int.natCast_zero,Int.add_zero] at e
  have e3 : (word s).testBit 3 = x (j+3) := h 3 (by decide)
  have e6 : (word s).testBit 6 = x (j+6) := h 6 (by decide)
  rw [read,← e,← e3,← e6]
  exact test s.1 s.2.1 s.2.2

/-- One row executes the chosen list. After any initial sublist, the
physical readout is precisely the result of that sublist. -/
theorem readout (xs ys : List Bool) (s : State) :
    read (run (processor.initial (xs++ys) s) (processor.ticks xs))
      (processor.ticks xs - (processor.cells xs:Int)) = processor.result xs s := by
  have hit := (Processor.split valid xs ys (processor.prepared _ s)).2
  apply visible
  intro i hi
  change (processor.word (processor.result xs s)).testBit i = _
  rw [hit i hi,Processor.frame]
  congr 1
  omega

theorem noncommuting :
    processor.result [false,true] (false,false,true) ≠
    processor.result [true,false] (false,false,true) := by decide

end Triple
end Rule30.Routing
