import Rule30.Quad.Shuttle

/-!
A five-tick selector. The first input chooses either the second
input or the NOR of the second and third. With the second forced
low only on the true branch, a single chosen data cell determines
the answer in each case.
-/
namespace Rule30.Quad.Funnel
open Center Center.Cycle Center.Masks Center.Reverse
open Motion (Left Tape words)
open Compact (Suffix)

def choose (s a b : Bool) := if s then !(a || b) else a
def value (x : Row) (j : Int) := choose (x (j+1)) (x (j+2)) (x (j+3))

def first := [(true,false)]
def rest := words 4 11 0
def gate (v : Tape) := Motion.code (Motion.push false (Motion.code v rest)) first

def yes := (zeroes 13 0 &&& (full 13 ^^^ zeroes 13 1)) |||
  ((full 13 ^^^ zeroes 13 0) &&& zeroes 13 1 &&& zeroes 13 2)

def classBits (b : Bool) := if b then yes else full 13 ^^^ yes

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem valid (b : Bool) :
    let endBit := mask 13 false b
    let path := Motion.scan 13 endBit rest
    classBits b &&& Motion.scan 13 (Motion.pin false path) first = classBits b :=
  by decide +revert +kernel

variable {x : Row} {j : Int} {v : Tape} {a : Nat}

private theorem permitted (x : Row) (j : Int) :
    Member x j 13 (classBits (value x j)) := by
  let w := word x (j+1) 13
  have lo : w.testBit 0=x (j+1) := by
    simpa [w] using word_bit x (j+1) (show 0<13 by decide)
  have mid : w.testBit 1=x (j+2) := by
    rw [show j+2=j+1+↑(1:Nat) by omega]
    exact word_bit x (j+1) (by decide)
  have hi : w.testBit 2=x (j+3) := by
    rw [show j+3=j+1+↑(2:Nat) by omega]
    exact word_bit x (j+1) (by decide)
  have bound : w<2^13 := short _ _ _
  have z : yes.testBit w=value x j := by
    simp only [yes,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,
      zeroes_bit (by decide : 0<13) bound,zeroes_bit (by decide : 1<13) bound,
      zeroes_bit (by decide : 2<13) bound,full_bit,decide_eq_true bound,lo,mid,hi,value]
    cases x (j+1) <;> cases x (j+2) <;> cases x (j+3) <;> rfl
  change (classBits (value x j)).testBit w=true
  cases e : value x j <;> simp [classBits,Nat.testBit_xor,full_bit,bound,z,e]

private theorem bit {b : Bool} (h : Member x j 13 (mask 13 false b)) :
    x (j+1)=b := by
  have e : (word x (j+1) 13).testBit 0=x (j+1) := by
    simpa using word_bit x (j+1) (show 0<13 by decide)
  unfold Member at h
  cases b <;> simp only [mask,if_true,if_false,Bool.false_eq_true,full_bit,
    decide_eq_true (short _ _ _),zeroes_bit (show 0<13 by decide)
      (short _ _ _),Nat.testBit_xor,e] at h <;> simpa using h

theorem execute (h : Left x j (gate v)) :
    Left (run x 5) (j-1) v ∧ run x 5 j=value x j ∧
    x j=true ∧ step x j=false ∧
    ∀ i<4, run (step x) i (j-1)=(11:Nat).testBit i := by
  have m := Motion.restrict (permitted x j) (valid (value x j))
  obtain ⟨l,z⟩ := h.execute (by decide : 0<13) m
  have u := l.unshift z
  obtain ⟨r,t⟩ := l.drop.execute (by decide : 0<13) u
  have b := bit t
  rw [Int.sub_add_cancel] at b
  refine ⟨r,b,h.head,l.head,?_⟩
  intro i hi
  have e := Probe.trace l.drop (show 0<13 by decide) u i hi
  simpa only [rest,words,List.getElem_ofFn] using e

def fold (a : Nat) := Compact.drive ((driven a true) <<< 1) 11 4

theorem folded (h : Left x j (gate v)) (s : Suffix x (j+1) a) :
    Suffix (run x 5) j (fold a) := by
  obtain ⟨_,_,u,z,t⟩ := execute h
  have q := s.pulse
  rw [u] at q
  have f : Suffix (step x) (j-1+1) (driven a true <<< 1) := by
    rw [Int.sub_add_cancel]
    intro i
    rw [Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [z]
    | succ i =>
      rw [decide_eq_true (by omega),Bool.true_and,Nat.succ_sub_one,q]
      congr 1
      omega
  have p := f.script t
  rw [Int.sub_add_cancel] at p
  exact p

end Rule30.Quad.Funnel
