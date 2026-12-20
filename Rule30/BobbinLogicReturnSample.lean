import Rule30.BobbinLogicReturnCountdown
import Rule30.BobbinLogicAffinePower

/-! A finite exact test for an unbounded register. If the observed
whole words agree for zero and one copy of a block, they agree for
every number of copies. The block boundaries may disagree. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Sample
open Action (act below rep)
set_option Elab.async false

variable {l r a b u v : Tape}

theorem conjugate (e : u++a=a++v) (n : Nat) : rep u n++a=a++rep v n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep,List.append_assoc,ih,←List.append_assoc,e,List.append_assoc,rep]

theorem extend (e : l++r=a++b) (g : l++u++r=a++v++b) (n : Nat) :
    l++rep u n++r=a++rep v n++b := by
  rcases List.append_eq_append_iff.mp e with ⟨x,h,k⟩|⟨x,h,k⟩
  · rw [h,k] at g ⊢
    have f : u++x=x++v := by
      apply List.append_cancel_left (as:=l)
      apply List.append_cancel_right (bs:=b)
      simpa only [List.append_assoc] using g
    simp only [List.append_assoc]
    rw [←List.append_assoc (rep u n),conjugate f,List.append_assoc]
  rw [h,k] at g ⊢
  have f : v++x=x++u := by
    apply List.append_cancel_left (as:=a)
    apply List.append_cancel_right (bs:=r)
    simpa only [List.append_assoc] using g.symm
  simp only [List.append_assoc]
  rw [←List.append_assoc (rep v n),conjugate f,List.append_assoc]

structure Rod where
  write : Digit
  left : Tape
  unit : Tape
  right : Tape

def Rod.raw (a : Rod) (n : Nat) : State := ⟨a.write,a.left++rep a.unit n++a.right⟩
def Rod.atCount (a : Rod) (n : Nat) := a.raw (Stack.count n)

theorem Rod.extends {a b : Rod} (e : a.raw 0=b.raw 0) (g : a.raw 1=b.raw 1) (n : Nat) :
    a.raw n=b.raw n := by
  simp only [raw,State.mk.injEq,rep,List.append_nil] at e g
  exact (State.mk.injEq ..).mpr ⟨e.1,extend e.2 g.2 n⟩

/-- On a fixed path, an inert block of input gives one block of output.
The actual execution of the input without copies supplies that path. -/
theorem repeated (a : Rod) (h : Nat)
    (fixes : ∀s : Tape,s.length=h → act a.unit s=s) :
    ∃b : Rod,∀n,turns (a.raw n) h=b.raw n := by
  obtain ⟨s,m,e⟩ := Stack.Countdown.execution a.write (a.left++a.right) h
  let f := act a.left s
  have p := fixes f ((Action.length _ _).trans m)
  refine ⟨⟨(turns ⟨a.write,a.left++a.right⟩ h).write,below a.left s,below a.unit f,
          below a.right f⟩,fun n => ?_⟩
  have k := Affine.multiply p n
  rw [Action.append] at e
  have z := Scale.closes (i:=s) (a:=a.left++rep a.unit n++a.right)
    (p:=a.write) (q:=(turns ⟨a.write,a.left++a.right⟩ h).write)
    (by rw [Action.append,Action.append,show act a.left s=f by rfl,k.1];exact e)
  rw [m,Action.below.product,Action.below.product,Action.append,
      show act a.left s=f by rfl,k.1,k.2] at z
  exact z

theorem offset (d n : Nat) : Stack.count (d+n)=Stack.count d+5^d*Stack.count n := by
  induction d with
  | zero => simp [Stack.count]
  | succ d ih =>
    rw [Nat.succ_add,Stack.count,ih,Stack.count,Nat.pow_succ',Nat.mul_add,←Nat.mul_assoc]
    omega

def Rod.tail (a : Rod) (d : Nat) : Rod :=
  ⟨a.write,a.left++rep a.unit (Stack.count d),rep a.unit (5^d),a.right⟩

theorem Rod.advance (a : Rod) (d n : Nat) :
    a.atCount (d+n)=(a.tail d).raw (Stack.count n) := by
  simp only [atCount,raw,tail,offset,Action.rep.add,Action.rep.mul,List.append_assoc]

def enough (h d : Nat) := h≤d+d/2

theorem complete (a b : Rod) {h d : Nat} (w : enough h d)
    (test : ∀n,n≤d+1 → turns (a.atCount n) h=b.atCount n) (n : Nat) :
    turns (a.atCount n) h=b.atCount n := by
  by_cases low : n<d
  · exact test n (by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
  have fixes (s : Tape) (l : s.length=h) : act (a.tail d).unit s=s :=
    Affine.hidden a.unit s d (by rw [l];exact w)
  obtain ⟨c,e⟩ := repeated (a.tail d) h fixes
  have corner (i : Nat) (z : i≤1) : c.raw (Stack.count i)=(b.tail d).raw (Stack.count i) := by
    rw [←e,←Rod.advance,←Rod.advance]
    exact test _ (by omega)
  rw [Rod.advance,Rod.advance,e]
  exact Rod.extends (corner 0 (by decide)) (corner 1 (by decide)) _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Sample
