import Rule30.WatchFifteenRead

/-!
A literal AND controls the speed. Initially its operands are adjacent
cells beyond the last block. Tick 27 writes the result eight sites
inside that block. A separate copy with only that bit changed takes
the opposite speed, for every input pair and every remaining count.
-/
namespace Rule30.Watched.Control.Fifteen.Gate

open Store

def literal (a b : Bool) := 1+2*a.toNat+4*b.toNat
def operand (a b : Bool) (extra : Nat) := literal a b+2^256*extra

def token (x : Nat) := go 3 (block x)
def edit (v : Bool) (y : Nat) := if v then y ^^^ 2^7 else y
def head (x : Nat) (v : Bool) := pack 3 (edit v (token x))
def steps (v f : Bool) := if f then 13 else if v then 23 else 25
def mode (v : Bool) : Phase := if v then 2 else 10
def result (x : Nat) (v f : Bool) := go (steps v f) (head x v)

def Branch (v f : Bool) (y : Nat) := if f then Fast y else Word (mode v) y

private def trial (v f : Bool) (y : Nat) :=
  if f then y%2^20==0xc46b0
  else if v then y%2^31==0x5e729a98
  else y%2^27==0x1ed2903

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 14000 in
private theorem cases_checked : ∀ a b v : Bool,
    let x := literal a b
    let f := (a && b) ^^ v
    safe 3 (block x)=true ∧ (token x).testBit 7=(a && b) ∧
    safe (steps v f) (head x v)=true ∧ trial v f (result x v f)=true := by
  decide +kernel

variable {a b v f : Bool} {x y n : Nat}

private theorem block_match (h : Match x y n) :
    Match (block x) (block y) (n+15) := by
  have e : block x%2^(n+15)=block y%2^(n+15) := by
    have p (z : Nat) : block z%2^(n+15)=block (z%2^n) := Cover.match_start true rfl
    rw [p,p,h.clip]
  intro i hi
  exact ((Match.same e) i hi).trans ((initial _ _) i hi).symm

private theorem pack_match (h : Match x y n) (d : Nat) :
    Match (pack d x) (pack d y) (n+15*d) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [pack,pack,Nat.mul_succ,←Nat.add_assoc]
    exact block_match ih

private theorem edit_match (h : Match x y n) (v : Bool) :
    Match (edit v x) (edit v y) n := by
  cases v
  · exact h
  intro i hi
  simp only [edit,if_true,Nat.testBit_xor,h i hi]

private theorem confirmed (m : Match x y 31) (h : trial v f y=true) : Branch v f x := by
  cases f
  · cases v
    · have z : y%2^27=0x1ed2903 := beq_iff_eq.mp h
      refine ⟨9,by decide,?_⟩
      rw [show Cover.width (family (mode false)) 9=27 by decide,
        show Cover.word (family (mode false)) 9=0x1ed2903 by decide,
        (m.restrict (show 27≤31 by decide)).clip,z]
    have z : y%2^31=0x5e729a98 := beq_iff_eq.mp h
    refine ⟨3,by decide,?_⟩
    rw [show Cover.width (family (mode true)) 3=31 by decide,
      show Cover.word (family (mode true)) 3=0x5e729a98 by decide,m.clip,z]
  change Fast x
  rw [Fast,(m.restrict (show 20≤31 by decide)).clip]
  exact beq_iff_eq.mp h

def Data (x : Nat) (a b : Bool) := x%2^256=literal a b

theorem formed (a b : Bool) (extra : Nat) : Data (operand a b extra) a b := by
  have p : literal a b<2^256 := by cases a <;> cases b <;> decide
  rw [Data,operand,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p]

theorem Data.bits (h : Data x a b) : x.testBit 1=a ∧ x.testBit 2=b := by
  have m := Match.same (n:=256) h
  rw [m 1 (by decide),m 2 (by decide)]
  cases a <;> cases b <;> decide

theorem Data.run (h : Data x a b) (v : Bool) :
    let f := (a && b) ^^ v
    safe 3 (block x)=true ∧ (token x).testBit 7=(a && b) ∧
    safe (steps v f) (head x v)=true ∧ Branch v f (result x v f) := by
  let f := (a && b) ^^ v
  obtain ⟨a₁,b₁,c₁,d₁⟩ := cases_checked a b v
  have r := block_match (Match.same (n:=256) h)
  obtain ⟨a₂,b₂⟩ := transfer (n:=244) (Fifteen.bits 3) (r.restrict (by rw [size];omega))
  change Match (token x) (token (literal a b)) 244 at b₂
  have t := pack_match (edit_match b₂ v) 3
  have l : steps v f≤25 := by unfold steps;repeat' first | split | omega
  obtain ⟨c₂,d₂⟩ := transfer (n:=31) (Fifteen.bits (steps v f)) (t.restrict (by rw [size];omega))
  exact ⟨a₂.trans a₁,(b₂ 7 (by decide)).trans b₁,c₂.trans c₁,confirmed d₂ d₁⟩

end Rule30.Watched.Control.Fifteen.Gate
