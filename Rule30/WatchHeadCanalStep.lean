import Rule30.WatchHeadCanalWall

/-!
Maintain a verified prefix for each tick of an incoming packet.
The next bit of the unrestricted eastern suffix can take either value.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Plan.Packed

structure Stage where
  fixed : Nat
  bits : Nat
  free : List Nat

namespace Stage

def width (d : Stage) := d.fixed+6
def val (d : Stage) (v : Nat) := d.bits+2^d.fixed*v
def holds (d : Stage) (x : Row) (b : Int) :=
  ∃ v∈d.free, Has x (b+1) d.width (d.val v)

def output (d : Stage) (t v : Nat) (a : Bool) :=
  evolve (join 1 1 (clock t).toNat (join 1 d.width (d.val v) a.toNat)) 1

def accepts (d : Stage) (z : Nat) :=
  d.free.any fun v => d.val v == z%2^d.width

def valid (d e : Stage) (t : Nat) : Bool :=
  decide (e.width≤d.width) && d.free.all fun v =>
    (clock t || !(d.val v).testBit 0) &&
    (e.accepts (d.output t v false) && e.accepts (d.output t v true))

private theorem bit (x : Row) (j : Int) : Has x j 1 (x j).toNat := by
  intro i hi
  rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x j <;> decide

variable {d e : Stage} {x : Row} {b : Int} {t : Nat}

theorem advance (h : Lower x b t) (p : d.holds x b) (q : d.valid e t=true) :
    ¬hit x b ∧ Lower (step x) b (t+1) ∧ e.holds (step x) b := by
  obtain ⟨v,hv,u⟩ := p
  rw [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at q
  have f := q.2 v hv
  rw [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_true] at f
  have dark : ¬hit x b := by
    rintro ⟨i,j⟩
    have l := u 0 (by simp [width])
    rw [Int.natCast_zero,Int.add_zero,j] at l
    rw [h.current] at i
    rcases f.1 with a|a
    · simp [a] at i
    simp [a] at l
  refine ⟨dark,h.next dark,?_⟩
  let a := x (b+1+↑d.width)
  have vld : e.accepts (d.output t v a)=true := by
    cases a
    · exact f.2.1
    exact f.2.2
  rw [accepts,List.any_eq_true] at vld
  obtain ⟨j,hj,k⟩ := vld
  refine ⟨j,hj,?_⟩
  have c := bit x b
  rw [h.current] at c
  have left := c.append (u.append (bit x _))
  have l := left.after (m:=e.width) 1 (by omega)
  intro i hi
  rw [beq_iff_eq.mp k,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  exact l _ hi

end Stage

def trace (x : Row) (b : Int) (t k : Nat) :=
  (∀ u<k, Lower (run x u) b (t+u) ∧ ¬hit (run x u) b) ∧
  Lower (run x k) b (t+k)

def check : Nat → Stage → List Stage → Bool
  | _,d,[] => decide (16≤d.width) && d.free.all (fun v => d.val v%65536==0xadb)
  | t,d,e::es => d.valid e t && check (t+1) e es

theorem verified {x : Row} {b : Int} {t : Nat} {d : Stage} {ds : List Stage}
    (h : Lower x b t) (p : d.holds x b) (q : check t d ds=true) :
    trace x b t ds.length ∧ Has (run x ds.length) (b+1) 16 0xadb := by
  induction ds generalizing x t d with
  | nil =>
    obtain ⟨v,hv,u⟩ := p
    rw [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at q
    have e : d.val v%2^16=0xadb := beq_iff_eq.mp (q.2 _ hv)
    refine ⟨⟨fun i hi => by simp at hi,h⟩,?_⟩
    intro i hi
    rw [←e,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
    exact u i (by omega)
  | cons e es ih =>
    rw [check,Bool.and_eq_true] at q
    obtain ⟨a,f,k⟩ := Stage.advance h p q.1
    obtain ⟨⟨u,l⟩,r⟩ := ih f k q.2
    rw [List.length_cons,show es.length+1=1+es.length by omega,run_add]
    refine ⟨⟨?_,?_⟩,r⟩
    · intro j hj
      cases j with
      | zero => exact ⟨h,a⟩
      | succ i =>
        rw [show i+1=1+i by omega,run_add,←Nat.add_assoc]
        exact u i (by omega)
    rw [←Nat.add_assoc,run_add]
    exact l

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
