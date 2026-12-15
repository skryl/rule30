import Rule30.QuickStopLoopback

/-! All seven inputs of length at most two on a common finite patch. -/
namespace Rule30.Quick.Stop.Free.Port.Loopback

-- Two disjoint input masks. The first bit occupies site 22 directly.
-- The second is complemented at site 23. No mask selects a halt date.
def pair (a b : Bool) :=
  ((0x1e00 ^^^ (if a then 0x62a else 0) ^^^ (if b then 0 else 0x84)) <<< 20) ||| 0xa5a8e

def Pair (x : Row) (a b : Bool) := Primed x ∧ Upper x 46 (pair a b)

def single (v : Bool) := if v then 0x7a5a8e else 0x5a5a8e

def input : List Bool → Nat
  | [] => advance (single false)
  | [a] => single a
  | a::b::_ => pair a b

def row (w : List Bool) := seedRow (input w)

variable {x : Row} {a b : Bool}

theorem Pair.read (p : Pair x a b) : tape x=[a,b] ∧ append x=false := by
  obtain ⟨u,w,z,s⟩ := bits x
  rw [tape,append,present p.1,u,w,z,s,p.2.read (by decide)]
  cases a <;> cases b <;> decide

theorem Pair.reset (p : Pair x a b) : Primed (run x 11) := by
  apply p.1.reset
  rw [delay,p.2.read (by decide)]
  cases a <;> cases b <;> decide

theorem Pair.keep (p : Pair x a true) : Write (run x 11) := by
  have u := p.1.replay (n:=35) p.2
  refine ⟨?_,?_⟩
  · cases a
    · exact p.reset.neutral (i:=⟨25,by decide⟩) u (by decide +kernel)
    · exact p.reset.neutral (i:=⟨22,by decide⟩) u (by decide +kernel)
  rw [u.read (by decide)]
  cases a <;> decide +kernel

theorem last_of_operand (p : Primed x) {z : Nat} (e : operand x=z)
    (h : z.testBit 0=true ∧ z.testBit 1=b ∧ (z.testBit 1 && z.testBit 3)=false ∧
        choose z=2) : Last x b := by
  obtain ⟨u,w,_,s⟩ := bits x
  refine ⟨p,?_,?_,?_,?_⟩
  · rw [u,e,h.1]
  · rw [w,e,h.2.1]
  · rw [append,u,w,s,e,h.1,Bool.true_and,h.2.2.1]
  · rw [delay,e,h.2.2.2]

theorem Pair.remove (p : Pair x a false) : Last (run x 11) false := by
  have u := p.1.replay (n:=35) p.2
  apply last_of_operand p.reset (u.read (by decide))
  cases a <;> decide +kernel

theorem startTwo (a b : Bool) : Pair (row [a,b]) a b :=
  ⟨init (by cases a <;> cases b <;> decide),east _ _⟩

theorem startOne (a : Bool) : Last (row [a]) a := by
  have p : Primed (row [a]) := init (by cases a <;> decide)
  apply last_of_operand p ((east _ 27).read (by decide))
  cases a <;> decide +kernel

theorem empty : row []=run (row [false]) 11 := by
  funext i
  have h := startOne false
  by_cases l : i≤0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [h.pop.1.1]
    rw [row,seedRow,Decade.west]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  exact (east _ (j+1) j (by omega)).trans
    (h.1.replay (n:=j+1) (east _ _) j (by omega)).symm

theorem startEmpty : Done (row []) := by
  rw [empty]
  exact (startOne false).pop

end Rule30.Quick.Stop.Free.Port.Loopback
