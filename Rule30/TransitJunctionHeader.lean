import Rule30.TransitJunctionMachine

/-!
The four truth-table bits are present literally at every macrostep.
The inputs and the whole high register are stored by phase. All
programs operate at the same macrostep duration on blank tails.
Two extra check bits separate the sixteen possible header orbits.
-/
namespace Rule30.Transit.Junction
open Ruler Panel
open HeadContact (Train)

def tag5 (f : Test) :=
  !f false false && (f false true || f true true) &&
    (!f true false || (f false true && f true true))

def tag6 (f : Test) :=
  f false false && !f true false && !f false true && f true true

def header (f : Test) : Row := fun j =>
  if j=0 then true else if j=1 then f false false else if j=2 then f true false
  else if j=3 then f false true else if j=4 then f true true
  else if j=5 then tag5 f else if j=6 then tag6 f else false

def program (x : Row) : Test := fun a b =>
  if b then (if a then x 4 else x 3) else (if a then x 2 else x 1)

private def table (a b c d : Bool) : Test :=
  fun u v => if v then (if u then d else c) else (if u then b else a)

private theorem table_eq (f : Test) :
    table (f false false) (f true false) (f false true) (f true true)=f := by
  funext a b
  cases a <;> cases b <;> rfl

def Valid (x : Row) := x 0=true ∧ x 5=tag5 (program x) ∧ x 6=tag6 (program x)

instance (x : Row) : Decidable (Valid x) := by unfold Valid;infer_instance

variable (f : Test)

theorem header_stop : ∀ j>6, header f j=false := by
  intro j h
  simp [header,show j≠0 by omega,show j≠1 by omega,show j≠2 by omega,
    show j≠3 by omega,show j≠4 by omega,show j≠5 by omega,show j≠6 by omega]

private def packed (f : Test) : Nat → Nat
  | 0 => 1+2*(f false false).toNat+4*(f true false).toNat+8*(f false true).toNat+
      16*(f true true).toNat+32*(tag5 f).toNat+64*(tag6 f).toNat
  | t+1 =>
    let x := packed f t
    x ^^^ ((x >>> 1) ||| (x >>> 2))

private def display (w : Nat) : Row := fun j => w.testBit j.toNat

private theorem first : ∀ a b c d : Bool,
    let f := table a b c d
    packed f 0<2^7 ∧ ∀ j : Fin 7, header f j.val=(packed f 0).testBit j.val := by
  decide +kernel

private theorem linked (t : Nat) (j : Int) (hj : 0≤j) :
    frame (header f) t j=(packed f t).testBit j.toNat := by
  induction t generalizing j with
  | zero =>
    have q := first (f false false) (f true false) (f false true) (f true true)
    rw [table_eq] at q
    rw [origin]
    by_cases h : j>6
    · rw [header_stop f _ h]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le q.1
        (Nat.pow_le_pow_right (by decide) (by omega)))).symm
    simpa only [Int.toNat_of_nonneg hj] using q.2 ⟨j.toNat,by omega⟩
  | succ n ih =>
    rw [add]
    change localRule (frame (header f) n (j+1-1)) (frame (header f) n (j+1))
      (frame (header f) n (j+1+1))=_
    rw [localRule,Int.add_sub_cancel,ih _ hj,ih _ (by omega),ih _ (by omega),
      packed,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      show (j+1).toNat=1+j.toNat by omega,show (j+1+1).toNat=2+j.toNat by omega]

private theorem periodic : ∀ a b c d : Bool,
    packed (table a b c d) 8=packed (table a b c d) 0 := by decide +kernel

private theorem distinct : ∀ a b c d : Bool, ∀ t : Fin 8,
    let f := table a b c d
    let x := display (packed f t.val)
    Valid x → ∀ u v : Bool, program x u v=f u v := by
  decide +kernel

theorem header_return : ∀ j≥0, frame (header f) 8 j=header f j := by
  intro j hj
  have v := periodic (f false false) (f true false) (f false true) (f true true)
  rw [table_eq] at v
  rw [linked f _ _ hj,v,← linked f _ _ hj,origin]

def engine : Train where
  seed := header f
  site := 0
  period := 8
  active := by decide
  start := by
    refine ⟨rfl,fun j h => ?_⟩
    simp [header,show j≠0 by omega,show j≠1 by omega,show j≠2 by omega,
      show j≠3 by omega,show j≠4 by omega,show j≠5 by omega,show j≠6 by omega]
  ready := header_return f

theorem authentic (t : Nat) (v : Valid (frame (header f) t)) :
    program (frame (header f) t)=f := by
  have h : ∀ j≥0, frame (header f) t j=display (packed f (t%8)) j := by
    have w := same ((engine f).reset (t/8)) (t%8)
    rw [Train.phase,← add,show (engine f).period=8 by rfl,Nat.div_add_mod] at w
    exact fun k u => (w k u).trans (linked f _ k u)
  have p : program (frame (header f) t)=program (display (packed f (t%8))) := by
    funext a b
    cases a <;> cases b <;> simp only [program] <;> exact h _ (by decide)
  rw [Valid,p,h _ (by decide : (0:Int)≤0),h _ (by decide : (0:Int)≤5),
    h _ (by decide : (0:Int)≤6)] at v
  have z := distinct (f false false) (f true false) (f false true) (f true true)
    ⟨t%8,by omega⟩
  rw [table_eq] at z
  rw [p]
  exact funext fun u => funext fun w => z v u w

variable (i : Nat) (q : State)

def seed := encode (engine f) i f q
def clock := 8*2^i

def inspect (i : Nat) (x : Row) (m : Nat) :=
  recover (engine (program x)) i (program x) x m

theorem literal (j : Int) (h : 0≤j) : seed f i q j=header f j := by
  rw [seed,encode,day,Train.spacing,Nat.mul_assoc]
  exact (engine f).reset _ _ h

theorem known : program (seed f i q)=f := by
  funext a b
  cases a <;> cases b <;> simp [program,literal f i q _ (by decide : (0:Int)≤1),
    literal f i q _ (by decide : (0:Int)≤2),literal f i q _ (by decide : (0:Int)≤3),
    literal f i q _ (by decide : (0:Int)≤4),header]

theorem decoded (m : Nat) : inspect i (seed f i q) m=trim q m := by
  rw [inspect,known,seed,current]

theorem unique (g : Test) (s : State) (h : seed f i q=seed g i s) :
    f=g ∧ q=s := by
  have p : f=g := by rw [← known f i q,h,known]
  have e := congrArg (fun x => inspect i x (q.h+s.h)) h
  have b : q.h+s.h<2^(q.h+s.h) := Nat.lt_two_pow_self
  simp only [decoded,trim,Nat.mod_eq_of_lt (show q.h<2^(q.h+s.h) by omega),
    Nat.mod_eq_of_lt (show s.h<2^(q.h+s.h) by omega)] at e
  exact ⟨p,e⟩

theorem time (n : Nat) : day (engine f) i n=clock i*n := rfl

theorem finite_seed (j : Int) (out : j< -2*↑(clock i*q.rank f) ∨ 6<j) :
    seed f i q j=false := by
  rw [seed]
  apply finite _ _ _ _ (header_stop f)
  rw [time,show (engine f).site=0 by rfl]
  omega

theorem execute : frame (seed f i q) (clock i)=seed f i (q.step f) := by
  have h := advance (engine f) i f q
  rw [time,Nat.mul_one] at h
  exact h

theorem trajectory (n : Nat) :
    frame (seed f i q) (clock i*n)=seed f i (q.iter f n) := by
  rw [← time f]
  exact forever _ _ _ _ _

end Rule30.Transit.Junction
