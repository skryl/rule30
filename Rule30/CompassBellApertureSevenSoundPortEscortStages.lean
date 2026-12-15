import Rule30.WatchHeadCanalSafe

/-! A checked eastern prefix for any actual stationary drive. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry
open Canal

def accepts (width bits : Nat) (d : Stage) :=
  decide (width≤d.width) && d.free.all (fun v => d.val v%2^width==bits)

/-- The station drives the eastern prefix as long as its bits agree
with the actual trajectory. No western boundary assumption. -/
def pass (d e : Stage) (a : Bool) : Bool :=
  decide (e.width≤d.width) && d.free.all fun v =>
    e.accepts (d.output a.toNat v false) && e.accepts (d.output a.toNat v true)

private theorem bit (x : Row) (j : Int) : Packet.Has x j 1 (x j).toNat := by
  intro i hi
  rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x j <;> decide

variable {d e : Stage} {x : Row} {b : Int} {t k m : Nat}

theorem transmit (a : Bool) (h : x b=a) (p : d.holds x b) (q : pass d e a=true) :
    e.holds (step x) b := by
  obtain ⟨v,hv,u⟩ := p
  rw [pass,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at q
  have f := q.2 v hv
  rw [Bool.and_eq_true] at f
  let w := x (b+1+↑d.width)
  have vld : e.accepts (d.output a.toNat v w)=true := by
    cases w
    · exact f.1
    exact f.2
  rw [Stage.accepts,List.any_eq_true] at vld
  obtain ⟨j,hj,l⟩ := vld
  refine ⟨j,hj,?_⟩
  have c := bit x b
  have z : Canal.clock a.toNat=a := by cases a <;> decide
  rw [h,←z] at c
  have left := c.append (u.append (bit x _))
  have v := left.after (m:=e.width) 1 (by omega)
  intro i hi
  rw [beq_iff_eq.mp l,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  exact v i hi

def check (m v : Nat) (f : Nat → Bool) : Nat → Stage → List Stage → Bool
  | _,d,[] => accepts m v d
  | t,d,e::es => pass d e (f t) && check m v f (t+1) e es

theorem checked {f : Nat → Bool} {ds : List Stage} {v : Nat}
    (p : d.holds x b) (q : check m v f t d ds=true)
    (h : ∀s<ds.length,run x s b=f (t+s)) :
    Packet.Has (run x ds.length) (b+1) m v := by
  induction ds generalizing x t d with
  | nil =>
    obtain ⟨w,hw,u⟩ := p
    rw [check,accepts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at q
    have e : d.val w%2^m=v := beq_iff_eq.mp (q.2 _ hw)
    intro i hi
    rw [←e,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
    exact u i (by omega)
  | cons e es ih =>
    rw [check,Bool.and_eq_true] at q
    have l := transmit (f t) (h 0 (by simp)) p q.1
    rw [List.length_cons,show es.length+1=1+es.length by omega,run_add]
    refine ih l q.2 ?_
    intro s a
    rw [←run_add,h _ (by simp;omega),Nat.add_assoc]

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
