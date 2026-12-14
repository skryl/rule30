import Rule30.CompassTrain

/-!
Each side control and target is an independent literal input. The
schedule ignores all the operand bits. On one common setting every
one of the 2n+1 input bits is essential, even with arbitrary fixed
exteriors. A single flip at that site reverses the final answer.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ribbon.Train
open Ruler

def Stage.toggle (o : Stage) (side : Bool) : Stage :=
  if side then {o with side:=!o.side} else {o with target:=!o.target}

def pin (u : List Stage) (o : Stage) (p : List Stage) (s : Bool) : Int :=
  -↑(width (u++o::p))+↑(width p)+↑s.toNat

theorem constants (u v : List Stage) (h : u.length=v.length) :
    width u=width v ∧ cost u=cost v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons o u ih =>
    cases v with
    | nil => simp at h
    | cons g v =>
      have a := ih v (by simpa using h)
      rw [width.cons,width.cons,cost,cost]
      unfold ticks jump depth
      rw [a.1,a.2]
      exact ⟨rfl,rfl⟩

theorem pin.inside (u : List Stage) (o : Stage) (p : List Stage) (s : Bool) :
    -↑(width (u++o::p))≤pin u o p s ∧ pin u o p s<0 := by
  have f : width p+750≤width (u++o::p) := by
    induction u with
    | nil => rw [List.nil_append,width.cons];have := jump.wide p;omega
    | cons a u ih => rw [List.cons_append,width.cons];omega
  unfold pin
  cases s <;> simp [Bool.toNat] <;> omega

private theorem sameSizes (u : List Stage) (o : Stage) (p : List Stage) (s : Bool) :
    width (u++o.toggle s::p)=width (u++o::p) ∧
    jump (u++o.toggle s::p)=jump (u++o::p) := by
  have e := (constants (u++o.toggle s::p) (u++o::p) (by simp)).1
  unfold jump depth
  rw [e]
  exact ⟨rfl,rfl⟩

private theorem bitwise (o : Stage) (p : List Stage) (s : Bool) (j : Int) :
    block (o.toggle s) p j=(block o p j ^^ decide (j=↑s.toNat)) := by
  cases s <;> by_cases h : j=0 <;> by_cases g : j=1 <;>
    simp [block,Stage.toggle,Bool.toNat,h,g] <;> omega

theorem strip.toggle (u : List Stage) (o : Stage) (p : List Stage) (s : Bool) (j : Int) :
    strip (u++o.toggle s::p) j=
      (strip (u++o::p) j ^^ decide (j=pin u o p s)) := by
  induction u generalizing j with
  | nil =>
    simp only [List.nil_append,strip,pin,width.cons]
    split
    · rw [decide_eq_false (by omega),Bool.xor_false]
    rw [bitwise]
    congr 2
    exact propext (by omega)
  | cons a u ih =>
    obtain ⟨w,z⟩ := sameSizes u o p s
    have l := (pin.inside u o p s).2
    have d : pin (a::u) o p s=pin u o p s-↑(jump (u++o::p)) := by
      unfold pin
      rw [List.cons_append,width.cons]
      omega
    rw [d]
    simp only [List.cons_append,strip,z]
    split
    · rw [ih]
      congr 2
      exact propext (by omega)
    have e : block a (u++o.toggle s::p)=block a (u++o::p) := by
      funext k
      unfold block depth
      rw [w]
    rw [e,decide_eq_false (by omega),Bool.xor_false]

/-- Changing an operand changes just its one raw input site. -/
theorem compile.toggle (u : List Stage) (o : Stage) (p : List Stage) (s b : Bool)
    (z : Row) (j : Int) :
    compile (u++o.toggle s::p) b z j=
      (compile (u++o::p) b z j ^^ decide (j=pin u o p s)) := by
  have h := pin.inside u o p s
  rw [compile,compile,(sameSizes u o p s).1]
  split
  · rw [decide_eq_false (by omega),Bool.xor_false]
  split
  · exact strip.toggle _ _ _ _ _
  rw [decide_eq_false (by omega),Bool.xor_false]

def pass : Stage := ⟨false,true,false⟩
def bus (n : Nat) := List.replicate n pass

def reverseOne (x : Row) (i : Int) : Row := fun j => x j ^^ decide (j=i)

theorem bus.value_eq (n : Nat) (b : Bool) : value (bus n) b=b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bus,List.replicate_succ,value]
    rw [show pass.apply b=b by cases b <;> rfl]
    exact ih

theorem value.append (p q : List Stage) (b : Bool) :
    value (p++q) b=value q (value p b) := by
  induction p generalizing b with
  | nil => rfl
  | cons o p ih => exact ih _

def result (n : Nat) (x : Row) :=
  run x (cost (bus n)) (↑(cost (bus n))-↑(width (bus n)))

def specimen (n : Nat) (z : Row) := compile (bus n) true z

theorem specimen.answer (n : Nat) (z : Row) : result n (specimen n z)=true :=
  (compile.final _ _ _).trans (bus.value_eq _ _)

theorem specimen.input (n : Nat) (z : Row) :
    result n (reverseOne (specimen n z) 0)=false := by
  have e : reverseOne (specimen n z) 0=compile (bus n) false z := by
    funext j
    by_cases h : j=0 <;> simp [reverseOne,specimen,compile,h]
  rw [e]
  exact (compile.final _ _ _).trans (bus.value_eq _ _)

theorem specimen.essential (m n : Nat) (s : Bool) (z : Row) :
    result (m+(n+1)) (reverseOne (specimen (m+(n+1)) z)
      (pin (bus m) pass (bus n) s))=false := by
  have base : bus (m+(n+1))=bus m++pass::bus n := by
    induction m with
    | zero => simp [bus,List.replicate_succ]
    | succ m ih =>
      rw [Nat.succ_add,bus,List.replicate_succ]
      change pass::bus (m+(n+1))=bus (m+1)++pass::bus n
      rw [ih]
      simp only [bus,List.replicate_succ,List.cons_append]
  have e : reverseOne (specimen (m+(n+1)) z) (pin (bus m) pass (bus n) s)=
      compile (bus m++pass.toggle s::bus n) true z := by
    funext j
    rw [reverseOne,specimen,base,compile.toggle]
  have h := constants (bus (m+(n+1))) (bus m++pass.toggle s::bus n) (by rw [base];simp)
  rw [e,result,h.1,h.2,compile.final,value.append,bus.value_eq,value,bus.value_eq]
  cases s <;> rfl

end Rule30.Rotor.Front.Pair.Compass.Ribbon.Train
