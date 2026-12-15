import Rule30.WatchHeadCanalPacket

/-!
Certify a lower bound on first arrival for every eastern input,
including nonperiodic signals. Each table row lists possible low
prefixes just east of the intact station at one ordinary tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier
open Packet Plan.Packed

structure Band where
  width : Nat
  possible : List Nat

def Holds (d : Band) (x : Row) (s : Int) :=
  ∃ z∈d.possible, Has x (s+1) d.width z

def out (t w z : Nat) (a : Bool) :=
  evolve (join 1 1 (clock t).toNat (join 1 w z a.toNat)) 1

def allowed (d : Band) (z : Nat) :=
  d.possible.any (fun y => y==z%2^d.width)

def link (t : Nat) (d e : Band) :=
  decide (0<d.width ∧ e.width≤d.width) && d.possible.all fun z =>
    (clock t || !z.testBit 0) &&
    (allowed e (out t d.width z false) && allowed e (out t d.width z true))

variable {s : Int} {x : Row} {t : Nat} {d e : Band}

private theorem cell (x : Row) (j : Int) : Has x j 1 (x j).toNat := by
  intro i hi
  rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x j <;> decide


theorem next (h : Lower x s t) (a : Holds d x s) (v : link t d e=true) :
    ¬hit x s ∧ Lower (step x) s (t+1) ∧ Holds e (step x) s := by
  obtain ⟨z,g,p⟩ := a
  rw [link,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at v
  have k := v.2 z g
  rw [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_true] at k
  have f : ¬hit x s := by
    rintro ⟨i,j⟩
    have u := p 0 v.1.1
    rw [Int.natCast_zero,Int.add_zero,j] at u
    rw [h.current] at i
    rcases k.1 with l|l
    · simp [l] at i
    simp [l] at u
  refine ⟨f,h.next f,?_⟩
  let b := x (s+1+↑d.width)
  have yes : allowed e (out t d.width z b)=true := by
    cases b
    · exact k.2.1
    exact k.2.2

  rw [allowed,List.any_eq_true] at yes
  obtain ⟨m,l,q⟩ := yes
  refine ⟨m,l,?_⟩
  have c := cell x s
  rw [h.current] at c
  have whole := c.append (p.append (cell x _))
  have y := whole.after (m:=e.width) 1 (by have := v.1.2;omega)
  intro i r
  rw [beq_iff_eq.mp q,Nat.testBit_mod_two_pow,decide_eq_true r,Bool.true_and]
  exact y i r

def valid : Nat → Band → List Band → Bool
  | _,_,[] => true
  | t,d,e::es => link t d e && valid (t+1) e es

theorem sound {ds : List Band} (h : Lower x s t) (a : Holds d x s)
    (v : valid t d ds=true) : trace x s t ds.length := by
  induction ds generalizing t x d with
  | nil => exact ⟨fun _ l => by simp at l,h⟩
  | cons e es ih =>
    rw [valid,Bool.and_eq_true] at v
    obtain ⟨w,y,z⟩ := next h a v.1
    obtain ⟨u,l⟩ := ih y z v.2
    rw [trace,List.length_cons,show es.length+1=1+es.length by omega,run_add]
    refine ⟨?_,?_⟩
    · intro j q
      cases j with
      | zero => exact ⟨h,w⟩
      | succ i =>
        rw [show i+1=1+i by omega,run_add,←Nat.add_assoc]
        exact u i (by omega)
    rw [←Nat.add_assoc];exact l

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier
