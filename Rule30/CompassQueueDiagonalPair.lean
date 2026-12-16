import Rule30.CompassSirenPhysical
import Rule30.CompassQueueBoundary

/-!
Quiet and marked equal-length inputs can be chosen arbitrarily deep
in one residue class of the Queue clock. This applies to every marked
program, with either the unmodified bit code or a fixed-width code
such as Siren's four-cell substitution.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Diagonal

open Pulse (Word)
open Plan (Target)
open CTS (initial next)
open Seal (state)

structure Packing where
  bits : Word → Word
  width : Nat
  room : 0<width
  length (u : Word) : (bits u).length=width*u.length
  join (u v : Word) : bits (u++v)=bits u++bits v
  ordered : body (bits [false])<body (bits [true])

def raw : Packing where
  bits := id
  width := 1
  room := Nat.one_pos
  length := by simp
  join := by simp
  ordered := by decide

def siren : Packing where
  bits := Siren.encode
  width := 4
  room := by decide
  length := Siren.size
  join := by intro u v;rw [Siren.encode,Siren.plain,List.map_append,Siren.join];rfl
  ordered := by decide

private theorem append (u v : Word) :
    body (u++v)=body u+2^(3*u.length)*body v := by
  have e := added 0 u v
  rw [formula,formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul,limit,Nat.zero_add] at e
  omega

private theorem copies (b : Bool) (a n : Nat) :
    List.replicate (a+n) b=List.replicate a b++List.replicate n b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih,List.cons_append]

namespace Packing
variable (c : Packing)

def value (b : Bool) (n : Nat) := body (c.bits (List.replicate n b))
def delta (n : Nat) := c.value true n-c.value false n
def scale (n : Nat) := 2^(3*(c.width*n))

theorem split (b : Bool) (a n : Nat) :
    c.value b (a+n)=c.value b a+c.scale a*c.value b n := by
  unfold value scale
  rw [copies,c.join,append,c.length,List.length_replicate]

theorem strict (n : Nat) : c.value false (n+1)<c.value true (n+1) := by
  have e : c.value false 1<c.value true 1 := c.ordered
  induction n with
  | zero => exact e
  | succ n ih =>
    rw [c.split false (n+1) 1,c.split true (n+1) 1]
    exact Nat.add_lt_add_of_lt_of_le ih (Nat.mul_le_mul_left _ (Nat.le_of_lt e))

theorem monotone (n : Nat) : c.value false n≤c.value true n := by
  cases n
  · exact Nat.le_refl _
  exact Nat.le_of_lt (c.strict _)

theorem deltaSplit (a n : Nat) :
    c.delta (a+n)=c.delta a+c.scale a*c.delta n := by
  unfold delta
  rw [c.split false,c.split true,Nat.mul_sub]
  have := c.monotone a
  have := Nat.mul_le_mul_left (c.scale a) (c.monotone n)
  omega

theorem changed (a n : Nat) :
    body (c.bits (List.replicate a false++List.replicate n true))=
      c.value false (a+n)+c.scale a*c.delta n := by
  rw [c.join,append,c.length,List.length_replicate,c.split,delta,Nat.mul_sub]
  have := Nat.mul_le_mul_left (c.scale a) (c.monotone n)
  change c.value false a+c.scale a*c.value true n=_
  omega

end Packing

private theorem repeatColor {m : Nat} {f : Nat → Nat} (h : ∀ i, f i<m) :
    ∃ i j, i<j ∧ f i=f j := by
  induction m generalizing f with
  | zero => have := h 0;omega
  | succ m ih =>
    by_cases high : ∃ i, f i=m
    · obtain ⟨a,e⟩ := high
      by_cases again : ∃ j, a<j ∧ f j=m
      · obtain ⟨j,g,b⟩ := again
        exact ⟨a,j,g,e.trans b.symm⟩
      have v (k : Nat) : f (a+1+k)<m := by
        have l := h (a+1+k)
        by_cases y : f (a+1+k)=m
        · exact False.elim (again ⟨_,by omega,y⟩)
        omega
      obtain ⟨i,j,g,b⟩ := ih (f:=fun k => f (a+1+k)) v
      exact ⟨a+1+i,a+1+j,by omega,b⟩
    apply ih
    intro i
    have b := h i
    have d : f i≠m := fun e => high ⟨i,e⟩
    omega

private theorem modulo {a d m : Nat} (e : a%m=(a+d)%m) : m ∣ d := by
  refine ⟨(a+d)/m-a/m,?_⟩
  rw [Nat.mul_sub]
  have := Nat.mod_add_div a m
  have := Nat.mod_add_div (a+d) m
  omega

variable (p : Target) (c : Packing)

private theorem choose (k m : Nat) (h : 0<m) :
    ∃ a n, k≤a ∧ 0<n ∧ a%p.prog.size=p.mark.val ∧ m ∣ c.scale a*c.delta n := by
  let position (i : Nat) := p.mark.val+p.prog.size*(k+i)
  obtain ⟨i,j,l,e⟩ := repeatColor (f:=fun i => c.delta (position i)%m)
    (fun _ => Nat.mod_lt _ h)
  have d : position i<position j := Nat.add_lt_add_left
    (Nat.mul_lt_mul_of_pos_left (by omega) p.prog.positive) _
  obtain ⟨n,r⟩ := Nat.exists_eq_add_of_lt d
  refine ⟨position i,n+1,?_,by omega,?_,?_⟩
  · have := Nat.le_mul_of_pos_left (k+i) p.prog.positive
    unfold position;omega
  · unfold position;rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.mark.isLt]
  apply modulo (a:=c.delta (position i))
  rw [←c.deltaSplit,←Nat.add_assoc,←r]
  exact e

private theorem start (w : Word) : initial p.prog w=state p 0 w := by
  simp [initial,state,Bell.phase]

private theorem quiet (n : Nat) :
    ¬Halts next p.marked (initial p.prog (List.replicate n false)) := by
  rintro ⟨m,g⟩
  rw [start] at g
  suffices h : ∀ j n, ¬p.marked (iterateSource next (state p j (List.replicate n false)) m) from
    h 0 n g
  clear g
  induction m with
  | zero =>
    intro j n
    cases n <;> simp [Plan.Target.marked,state,iterateSource,List.replicate_succ]
  | succ m ih =>
    intro j n
    cases n with
    | zero => exact silent (c:=state p j []) rfl _
    | succ n => rw [List.replicate_succ,iterateSource,Siren.zero];exact ih _ _

private theorem lit {a n : Nat} (mark : a%p.prog.size=p.mark.val) (pos : 0<n) :
    Halts next p.marked
      (initial p.prog (List.replicate a false++List.replicate n true)) := by
  have e (j r : Nat) (w : Word) :
      iterateSource next (state p j (List.replicate r false++w)) r=state p (j+r) w := by
    induction r generalizing j with
    | zero => simp [iterateSource]
    | succ r ih =>
      rw [List.replicate_succ,List.cons_append,iterateSource,Siren.zero,ih,
        show j+1+r=j+(r+1) by omega]
  refine ⟨a,?_⟩
  rw [start,e,Nat.zero_add]
  refine ⟨Fin.ext mark,?_⟩
  cases n with
  | zero => omega
  | succ n => rfl

/-- Both inputs have the same length, agree through at least k
leading zeros, and the positive one's body is larger by a positive
multiple of m and a multiple of 2^k. -/
theorem pair (k m : Nat) (h : 0<m) :
    ∃ u v : Word, ∃ d : Nat, u.length=v.length ∧ k≤u.length ∧
      u.take k=v.take k ∧ ¬Halts next p.marked (initial p.prog u) ∧
      Halts next p.marked (initial p.prog v) ∧
      body (c.bits v)=body (c.bits u)+d ∧ 0<d ∧ m∣d ∧ 2^k∣d := by
  obtain ⟨a,n,b,g,f,w⟩ := choose p c k m h
  refine ⟨List.replicate (a+n) false,List.replicate a false++List.replicate n true,
    c.scale a*c.delta n,by simp,by simp;omega,?_,quiet p _,lit p f g,c.changed ..,?_,w,?_⟩
  · rw [copies,List.take_append_of_le_length (by simp;omega),
      List.take_append_of_le_length (by simp;omega)]
  · apply Nat.mul_pos (Nat.two_pow_pos _)
    cases n with
    | zero => omega
    | succ n => exact Nat.sub_pos_of_lt (c.strict _)
  apply Nat.dvd_mul_right_of_dvd
  have := Nat.le_mul_of_pos_left a c.room
  exact Nat.pow_dvd_pow _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Diagonal
