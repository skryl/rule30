import Rule30.MovingLinkSupply

/-! A compressed prefix certificate with up to eleven uncertain bits.
Every physical step accounts for either next eastern cell. -/
namespace Rule30.QueueVeto.Hops
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Plan.Packed MovingLink.Course
variable {x : Row} {b : Int} {w n t : Nat}

structure Band where
  fixed : Nat
  bits : Nat
  tails : List Nat

namespace Band

def width (d : Band) := d.fixed+11
def val (d : Band) (v : Nat) := d.bits+2^d.fixed*v
def holds (d : Band) (x : Row) (b : Int) :=
  ∃ v∈d.tails, Has x (b+1) d.width (d.val v)

def output (d : Band) (t v : Nat) (q : Bool) :=
  evolve (join 1 1 (clock t).toNat (join 1 d.width (d.val v) q.toNat)) 1

def accepts (d : Band) (z : Nat) :=
  d.tails.any fun v => d.val v == z%2^d.width

def valid (d e : Band) (t : Nat) :=
  decide (e.width≤d.width) && d.tails.all fun v =>
    (clock t || !(d.val v).testBit 0) &&
    (e.accepts (d.output t v false) && e.accepts (d.output t v true))

theorem literal (x : Row) (j : Int) : Has x j 1 (x j).toNat := by
  intro i hi
  rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x j <;> decide

variable {d e : Band}

theorem advance (h : Lower x b t) (p : d.holds x b) (q : d.valid e t=true) :
    ¬hit x b ∧ Lower (step x) b (t+1) ∧ e.holds (step x) b := by
  obtain ⟨v,hv,u⟩ := p
  rw [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at q
  have f := q.2 v hv
  simp only [Bool.and_eq_true] at f
  have l := q.1
  have r : ¬hit x b := by
    rintro ⟨a,j⟩
    rw [h.current] at a
    have z := u 0 (by unfold width;omega)
    rw [Int.natCast_zero,Int.add_zero,j] at z
    have k := f.1
    simp [a,z] at k
  refine ⟨r,h.next r,?_⟩
  let y := x (b+1+↑d.width)
  have vld : e.accepts (d.output t v y)=true := by
    cases y
    · exact f.2.1
    exact f.2.2
  rw [accepts,List.any_eq_true] at vld
  obtain ⟨j,hj,k⟩ := vld
  refine ⟨j,hj,?_⟩
  have c := literal x b
  rw [h.current] at c
  have left := c.append (u.append (literal x _))
  have m := left.after (m:=e.width) 1 (by omega)
  intro i hi
  rw [beq_iff_eq.mp k,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  exact m _ hi

def through : Nat → Band → List Band → Band → Bool
  | t,d,[],e => d.valid e t
  | t,d,a::ds,e => d.valid a t && through (t+1) a ds e

theorem travel {ds : List Band} (h : Lower x b t) (p : d.holds x b)
    (q : through t d ds e=true) :
    trace x b t (ds.length+1) ∧ e.holds (run x (ds.length+1)) b := by
  induction ds generalizing x t d with
  | nil =>
    obtain ⟨a,f,k⟩ := advance h p q
    exact ⟨⟨fun i l => by rw [show i=0 by simp at l;omega];exact ⟨h,a⟩,f⟩,k⟩
  | cons j ds ih =>
    rw [through,Bool.and_eq_true] at q
    obtain ⟨a,f,k⟩ := advance h p q.1
    obtain ⟨⟨u,l⟩,r⟩ := ih f k q.2
    rw [List.length_cons,show ds.length+1+1=1+(ds.length+1) by omega,run_add]
    refine ⟨⟨?_,?_⟩,r⟩
    · intro i hi
      cases i with
      | zero => exact ⟨h,a⟩
      | succ i =>
        rw [show i+1=1+i by omega,run_add,←Nat.add_assoc]
        exact u i (by omega)
    rw [←Nat.add_assoc t 1,run_add x 1]
    exact l

end Band
end Rule30.QueueVeto.Hops
