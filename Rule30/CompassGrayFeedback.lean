import Rule30.CompassGrayWrite

/-!
Select j. At the next visit of j, its stored result literally
selects the record j+1 of the opposite word or passes it. The
opposite record still has its original value up to that visit.
The interval has restored all records except j and its immediate
predecessor, when one exists.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Gray
open Tally (point indexed)
open Ruler (frame)

theorem bitShift {n j : Nat} (s : j=index n) (i : Nat) :
    (n+2^j).testBit i=(n.testBit i ^^ decide (i=j)) := by
  by_cases lt : i<j
  · rw [Nat.add_comm,Nat.testBit_two_pow_add_gt lt,decide_eq_false (by omega),Bool.xor_false]
  by_cases eq : i=j
  · rw [eq,Nat.add_comm,Nat.testBit_two_pow_add_eq];simp
  obtain ⟨m,u⟩ := boundary n
  rw [←s] at u
  have e : n=point j (2*m) := by rw [point,←u,Nat.add_sub_cancel]
  have f : (n+2^j)/2^(j+1)=m := by rw [e,←Tally.increment,odd,Tally.quotient]
  have v : n/2^(j+1)=m := (HeadContact.split u).2.2.1
  rw [decide_eq_false eq,Bool.xor_false,show i=i-(j+1)+(j+1) by omega,
    Nat.testBit_add,Nat.testBit_add,f,v]

theorem restoredInterval {n j : Nat} (s : j=index n) (i : Nat) :
    (state (n+2^j)).record i=
      (((state n).record i ^^ decide (i=j)) ^^ decide (i+1=j)) := by
  rw [record,record,bitShift s,bitShift s]
  exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d))=(((a ^^ c) ^^ b) ^^ d)
    by decide) _ _ _ _

theorem promoted {n j : Nat} (s : j=index n) :
    j+1≤index (n+2^j) ∧ switch (n+2^j) (j+1)=(state (n+1)).record j := by
  have v := Nat.le_of_eq s
  obtain ⟨u,e,f,_⟩ := following v
  rw [switch,switch,decide_eq_true s] at e
  have t : j+1≤index (n+2^j) := by
    have a : j≠index (n+2^j) := of_decide_eq_false e
    omega
  have p : (n+2^j).testBit j=true := by
    rw [bitShift s,show n.testBit j=false from by
      have r := control n j v
      rw [decide_eq_true s] at r
      simpa using r]
    simp
  rw [← f,record,p,switch,←control _ _ t]
  simp [t]

theorem target {n j : Nat} (s : j=index n) :
    (state (n+2^j+1)).record (j+1)=
      ((state n).record (j+1) ^^ (state (n+1)).record j) := by
  rw [change,restoredInterval s,←(promoted s).2,switch]
  simp [show j+1+1≠j by omega]

theorem remainder {n j : Nat} (s : j=index n) (i : Nat)
    (a : i≠j) (b : i+1≠j) (c : i≠index (n+2^j)) :
    (state (n+2^j+1)).record i=(state n).record i := by
  rw [change,restoredInterval s]
  simp [a,b,c]

theorem suffix (n j i : Nat) :
    (state n).record (i+j)=(state (n/2^j)).record i := by
  rw [record,record,show i+j+1=i+1+j by omega,Nat.testBit_add,Nat.testBit_add]

/-- Either operand can be set independently with every record
at and above j+3 fixed. The bit at j+2 can differ. -/
theorem independent (j : Nat) (x y : Bool) (high : Words) :
    ∃ n, high.rank≤n ∧ j=index n ∧ (state n).record j=x ∧ (state n).record (j+1)=y ∧
      (∀ i, (state n).record (i+(j+3))=high.record i) := by
  let m := x.toNat+2*((x ^^ y).toNat+2*high.rank)
  let n := point j (2*m)
  have v : n+1=2^j*(2*m+1) := indexed j (2*m)
  have e : n/2^(j+1)=m := (HeadContact.split v).2.2.1
  have p : m%2=x.toNat ∧ m/2%2=(x ^^ y).toNat ∧ m/4=high.rank := by
    unfold m
    cases x <;> cases y <;> simp <;> omega
  have bound : high.rank≤n := by
    have f := Nat.div_le_self n (2^(j+1))
    rw [e] at f
    omega
  refine ⟨n,bound,(selected v).symm,?_,?_,?_⟩
  · rw [show n=point j (2*m) from rfl,position,show 2*m%2=0 by omega,show 2*m/2=m by omega,p.1]
    cases x <;> rfl
  · have g := suffix n (j+1) 0
    rw [Nat.zero_add,e] at g
    rw [g,record,Nat.testBit_zero,Nat.testBit_add_one,Nat.testBit_zero,p.1,p.2.1]
    cases x <;> cases y <;> rfl
  intro i
  rw [suffix,show j+3=j+1+2 by omega,Nat.pow_add,←Nat.div_div_eq_div_mul,e,
    show 2^2=4 by decide,p.2.2,atRank]

namespace Panel
variable (q : Panel)

theorem literal {n j : Nat} (s : j=index n) :
    q.old (n+2^j) j=(state (n+1)).record j ∧
      q.old (n+2^j) j=(q.result n j ^^ q.bias j) := by
  obtain ⟨a,b⟩ := q.handoff (Nat.le_of_eq s)
  have e := following (Nat.le_of_eq s)
  rw [correction,(q.line e.1).flag,e.2.1,switch,decide_eq_true s] at b
  exact ⟨by simpa using b,a⟩

theorem use {n j : Nat} (s : j=index n) :
    let k := n+2^j
    let x := q.rowAt k
    let value := q.result n j ^^ q.bias j
    x (q.receiver j)=value ∧ x (q.selector (j+1))=value ∧
      q.result k (j+1)=(q.old k (j+1) ^^ value) ∧
      (q.result k (j+1) ^^ q.correction k (j+1))=((state n).record (j+1) ^^ value) ∧
      (j+1=index k ↔ value=true) := by
  obtain ⟨a,b⟩ := q.literal s
  obtain ⟨t,u⟩ := promoted s
  obtain ⟨_,f,g,_,h⟩ := q.action t
  rw [u,←a] at f
  rw [f] at g
  rw [target s,←a] at h
  dsimp only
  rw [←b]
  refine ⟨rfl,f,g,h,?_⟩
  rw [a,←u,switch,decide_eq_true_eq]

theorem neighbor {n j : Nat} (s : j=index n) :
    q.rowAt (n+2^j) (q.receiver j+1)=false := by
  obtain ⟨m,e⟩ := (reached _ _).mpr (promoted s).1
  have g := (q.carry (Nat.le_refl _) e).1
  have p := q.below (j+1)
  have u := q.limit.1
  have r := q.positions
  exact g.gap _ (by unfold receiver;omega) (by unfold receiver Tally.Board.pulse;omega)

/-- Even arbitrary replacement data below the output cannot change
which bit is consumed in this adjacent XOR at the later visit. -/
theorem diagnostic {n j : Nat} (s : j=index n) (x : Row)
    (same : ∀ i>q.receiver j, x i=q.written n j i) :
    let r := q.receiver j
    let y := frame x (q.remaining n j)
    y r=(x r ^^ q.bias j) ∧ y (r+1)=false ∧
      frame y 1 (r-1)=(y (r-1) ^^ (x r ^^ q.bias j)) := by
  have f := q.change (Nat.le_of_eq s) x same
  have g := (f.2 _ (show q.receiver j+1>q.receiver j by omega)).trans (q.neighbor s)
  refine ⟨f.1,g,?_⟩
  rw [Pulse.update,Ruler.origin,Int.sub_add_cancel,
    show q.receiver j-1+2=q.receiver j+1 by omega,g,Bool.or_false,f.1]

end Panel
end Rule30.Rotor.Front.Pair.Compass.Gray
