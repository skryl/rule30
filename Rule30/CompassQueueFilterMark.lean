import Rule30.CompassQueueFilterTrace
import Rule30.CompassQueueMarked

/-!
Every unmarked Queue input has a marked extension beginning with a
zero. The two literal rows first differ exactly at the next terminal
tap. This supplies still undecided prefixes for every cyclic table,
including tables with nonempty appendants at every phase.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Filter
open Plan (Target)
open CTS (Program Config initial next)
open Pulse (Word)

def Mark (p : Target) (w : Word) := Halts next p.marked (initial p.prog w)

/-- Before any generated output enters the head, the original tape
alone fixes the phase of each consumed symbol. -/
theorem first_pass (p : Program) (q : Fin p.size) (u v : Word) :
    ∃ tail : Word, iterateSource next (⟨q,u++v⟩ : Config p) u.length =
      ⟨⟨(q.val+u.length)%p.size,Nat.mod_lt _ p.positive⟩,v++tail⟩ := by
  induction u generalizing q v with
  | nil =>
    refine ⟨[],?_⟩
    simp [iterateSource,Nat.mod_eq_of_lt q.isLt]
  | cons b u ih =>
    let r : Fin p.size := ⟨(q.val+1)%p.size,Nat.mod_lt _ p.positive⟩
    let out := if b then p.rules q else []
    obtain ⟨tail,h⟩ := ih r (v++out)
    refine ⟨out++tail,?_⟩
    rw [List.length_cons,List.cons_append,iterateSource]
    have e : next (⟨q,b::(u++v)⟩ : Config p)=⟨r,u++(v++out)⟩ := by
      cases b <;> simp [next,r,out]
    rw [e,h,List.append_assoc]
    congr 1
    apply Fin.ext
    dsimp only [r]
    rw [Nat.mod_add_mod,show q.val+1+u.length=q.val+(u.length+1) by omega]

theorem can_mark (p : Target) (w : Word) : ∃ v, Mark p (w++false::v) := by
  let b := w.length+1
  let k := p.prog.size*b+p.mark.val
  have le : b≤k := by
    have := Nat.le_mul_of_pos_right b p.prog.positive
    unfold k
    rw [Nat.mul_comm]
    omega
  let zeros := List.replicate (k-b) false
  let u := w++false::zeros
  have len : u.length = k := by
    simp [u,zeros]
    unfold b at *
    omega
  let q : Fin p.prog.size := ⟨0,p.prog.positive⟩
  obtain ⟨tail,h⟩ := first_pass p.prog q u [true]
  refine ⟨zeros++[true],u.length,?_⟩
  rw [show w++false::(zeros++[true])=u++[true] by simp [u]]
  change p.marked (iterateSource next (⟨q,u++[true]⟩ : Config p.prog) _)
  rw [h]
  refine ⟨?_,rfl⟩
  apply Fin.ext
  dsimp only [q]
  rw [Nat.zero_add,len]
  exact (Nat.mul_add_mod ..).trans (Nat.mod_eq_of_lt p.mark.isLt)

theorem zero_quiet (p : Target) (n : Nat) : ¬Mark p (List.replicate n false) := by
  have silent (q : Fin p.prog.size) (t : Nat) (k : Nat) :
      ¬p.marked (iterateSource next (⟨q,List.replicate k false⟩ : Config p.prog) t) := by
    induction t generalizing q k with
    | zero => cases k <;> simp [Target.marked,iterateSource,List.replicate_succ]
    | succ t ih =>
      cases k with
      | zero => exact ih q 0
      | succ k =>
        rw [List.replicate_succ,iterateSource]
        exact ih (p.inc q) k
  rintro ⟨t,h⟩
  exact silent ⟨0,p.prog.positive⟩ t n h

theorem front (p : Program) (w v : Word) :
    Rightmost ((code p).row (w++false::v)) ((code p).row w)
      ((panel p).tap (3*w.length+2)) := by
  have d : launch 0 (w++false::v) =
      launch 0 w+2^(3*w.length+2)*(1+2*body v) := by
    rw [added,limit,Nat.zero_add,Nat.add_comm _ (launch 0 w),Nat.pow_add,
      Nat.mul_assoc,show body (false::v)=2^2*(1+2*body v) by
        simp [body,Bool.toNat]; omega]
  rw [encoded,encoded,install,install,Panel.deck,Panel.deck,d]
  refine ⟨?_,(panel p).periodic _ _ _⟩
  rw [Turn.Panel.stride,decide_eq_true (by omega),Bool.xor_true]
  simp

/-- The date of the earliest possible difference at i, clipped at zero. -/
def date (p : Program) (i : Int) (n : Nat) :=
  (i-(panel p).tap (3*n+2)).toNat

variable {A Q : Type}

/-- The reading may use a block of any prescribed width, or even the
whole half-line at or to the right of the absolute origin i. -/
def feed (p : Program) (i : Int) (probe : (Nat → Bool) → A) (w : Word) (t : Nat) :=
  probe (fun j => run ((code p).row w) t (i+j))

theorem pending_mark (p : Target) (i : Int) (probe : (Nat → Bool) → A) (w : Word)
    (quiet : ¬Mark p w) {n : Nat} (h : n≤date p.prog i w.length) :
    Pending (Mark p) (feed p.prog i probe) (feed p.prog i probe w) n := by
  obtain ⟨v,hit⟩ := can_mark p w
  refine ⟨⟨_,hit,?_⟩,⟨w,quiet,fun _ _ => rfl⟩⟩
  intro t ht
  apply congrArg probe
  funext j
  unfold date at h
  exact ((front p.prog w v).after t).2 _ (by omega)

/-- One short word must be absent, simultaneously on the initial
portions of *all* unmarked orbits before their terminal taps arrive. -/
theorem constraint {m : Machine Q A} {p : Target} {i : Int} {probe : (Nat → Bool) → A}
    (e : m.Exact (Mark p) (feed p.prog i probe))
    (L : List Q) (all : ∀ q, m.Live q → q∈L) :
    ∃ v : List A, v.length ≤ L.length*(L.length+1)/2 ∧
      ∀ w, ¬Mark p w → ∀ t, t+v.length ≤ date p.prog i w.length →
        slice (feed p.prog i probe w) t v.length ≠ v := by
  obtain ⟨v,len,h⟩ := Machine.missing e L all
  exact ⟨v,len,fun w quiet _ ht => h _ _ (pending_mark p i probe w quiet ht)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Filter
