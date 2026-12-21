import Rule30.GridRevisitMajorityHigherTripleCross
import Rule30.GridWireHead

/-!
At a stationary site, the emitted trigger selects between two
read addresses. Changing the third later memory ray affects exactly
one of these reads, whichever aligns with that ray. The same site
continues to receives fresh inputs on an uninterrupted update chain.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Triple
open Wire.Head (lag operand time bounds execute)
set_option Elab.async false
set_option maxHeartbeats 1000000

def result (x : Row) (i : Int) := run x (lag x i) i

variable {x y z w : Row} {p i : Int} {s t u j k n m q : Nat} {b : Bool}

theorem decision (x : Row) (i : Int) :
    lag x i=(if keep x i then 1 else 2) := by
  rw [keep_eq,lag]
  cases x (i+1) <;> rfl

theorem Cross.timing (h : Cross x y z w i) :
    lag x i+lag y i=3 ∧ lag x i=lag z i ∧ lag y i=lag w i := by
  rcases h.control with ⟨a,c,d⟩
  rw [decision,decision,decision,decision,←c,←d,a]
  cases keep y i <;> decide

theorem conditional (h : Rightmost x z (i-2)) :
    (operand x i ^^ operand z i)=(!keep x i) ∧
      (result x i ^^ result z i)=(!keep x i) := by
  have f : (result x i ^^ result z i)=(operand x i ^^ operand z i) := by
    rw [result,result,Wire.Head.write,Wire.Head.write,h.2 i (by omega)]
    exact (by decide : ∀a b c : Bool,((a ^^ b) ^^ (a ^^ c))=(b ^^ c)) _ _ _
  rw [f]
  suffices r : (operand x i ^^ operand z i)=(!keep x i) from ⟨r,r⟩
  rw [operand,operand,keep_eq,←h.2 (i+1) (by omega),←h.2 (i-1) (by omega)]
  cases x (i+1)
  · simp
  exact (by decide : ∀a b c : Bool,a≠b →
    ((a ^^ !c) ^^ (b ^^ !c))=(!(!true))) _ _ _ h.1

theorem Cross.selected (h : Cross x y z w i) :
    lag x i+lag y i=3 ∧
    (operand x i ^^ operand z i ^^ operand y i ^^ operand w i)=true ∧
    (result x i ^^ result z i ^^ result y i ^^ result w i)=true := by
  obtain ⟨a,d⟩ := conditional h.data
  obtain ⟨c,e⟩ := conditional h.data'
  rw [Bool.xor_assoc _ (operand y i),Bool.xor_assoc _ (result y i),a,c,d,e,h.control.1]
  simp [h.timing.1]

theorem Arrival.dispatch (g : Arrival x t p b u) (e : s≤t) (n : Nat) :
    let a := run x (u+n+1)
    let d := u-t+n+1
    let z := extra x s u t
    let c := run (repair x t p b) d
    let f := run z d
    let h := run (put z p b) d
    lag a ↑n+lag c ↑n=3 ∧
      (operand a ↑n ^^ operand f ↑n ^^ operand c ↑n ^^ operand h ↑n)=true ∧
      (result a ↑n ^^ result f ↑n ^^ result c ↑n ^^ result h ↑n)=true :=
  (g.cross e n).selected

def whenAt (x : Row) (s j : Nat) := time x 0 s j
def argument (x : Row) (s j : Nat) := operand (run x (whenAt x s j)) 0
def output (x : Row) (s j : Nat) := run x (whenAt x s (j+1)) 0

theorem progress (x : Row) (s j : Nat) :
    whenAt x s j<whenAt x s (j+1) ∧ whenAt x s (j+1)≤whenAt x s j+2 := by
  have a := bounds (run x (whenAt x s j)) 0
  change whenAt x s j<whenAt x s j+lag (run x (whenAt x s j)) 0 ∧
    whenAt x s j+lag (run x (whenAt x s j)) 0≤whenAt x s j+2
  omega

theorem reached (x : Row) (h : s<q) :
    ∃j,q≤whenAt x s (j+1) ∧ whenAt x s (j+1)≤q+1 := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases e : q=s
    · subst q
      have a := progress x s 0
      rw [show whenAt x s 0=s by rfl] at a
      exact ⟨0,by omega,by omega⟩
    obtain ⟨j,a,d⟩ := ih (by omega)
    by_cases f : q<whenAt x s (j+1)
    · exact ⟨j,by omega,by omega⟩
    have u := progress x s (j+1)
    exact ⟨j+1,by omega,by omega⟩

theorem sameTime (h : Rightmost x y (-↑q)) (l : whenAt x s j≤q) :
    whenAt x s j=whenAt y s j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have a := progress x s j
    have b := ih (by omega)
    have e := (h.after (whenAt x s j)).2 (0+1) (by omega)
    change whenAt x s j+lag (run x (whenAt x s j)) 0=
      whenAt y s j+lag (run y (whenAt y s j)) 0
    rw [←b,lag,lag,e]

theorem receives (h : Rightmost x y (-↑(whenAt x s (j+1)))) :
    whenAt x s (j+1)=whenAt y s (j+1) ∧
    (∀t<whenAt x s (j+1),run x t 0=run y t 0) ∧
    argument x s j≠argument y s j ∧ output x s j≠output y s j := by
  have a := sameTime h (s:=s) (j:=j+1) (Nat.le_refl _)
  have b : ∀t<whenAt x s (j+1),run x t 0=run y t 0 :=
    fun t l => (h.after t).2 _ (by omega)
  have c : output x s j≠output y s j := by
    rw [output,output,←a]
    have e := (h.after (whenAt x s (j+1))).1
    rwa [show -↑(whenAt x s (j+1))+↑(whenAt x s (j+1))=(0:Int) by omega] at e
  refine ⟨a,b,?_,c⟩
  have f := (progress x s j).1
  have d := sameTime h (Nat.le_of_lt f)
  intro r
  apply c
  have act (x : Row) : output x s j=(run x (whenAt x s j) 0 ^^ argument x s j) :=
    execute x 0 _
  rw [act,act,b _ f,d,r]

/-- At least one literal in every consecutive pair supplies an
actual update on the uninterrupted chain beginning at s. -/
theorem instructions (x : Row) (a : Nat → Bool) (h : s<n) (l : 2*k+1<m) :
    let v := append x n m a
    ∃j r,2*k≤r ∧ r≤2*k+1 ∧
      let z := append x n m (alter a r)
      whenAt v s (j+1)=n+r ∧ whenAt z s (j+1)=n+r ∧
      (∀t<n+r,run v t 0=run z t 0) ∧
      argument v s j≠argument z s j ∧ output v s j≠output z s j := by
  let v := append x n m a
  obtain ⟨j,g,f⟩ := reached v (s:=s) (q:=n+2*k) (by omega)
  let r := whenAt v s (j+1)-n
  have e : whenAt v s (j+1)=n+r := by unfold r;omega
  have z := literal x n a (l:=m) (j:=r) (by omega)
  rw [←e] at z
  have c := receives (x:=v) (s:=s) (j:=j) z
  rw [e] at c
  exact ⟨j,r,by omega,by omega,e,c.1.symm,c.2⟩

end Rule30.Grid.Revisit.Majority.Higher.Triple
