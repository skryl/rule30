import Rule30.DoubleRelayBobbinTrackLatchDuoEastFlex

/-! On an active beam, the two western neighbors fix the orientation
and start of a genuine 0110 packet. The start can be scheduled at
the strobe or any appointed odd displacement. The choice depends
only on the neighbors. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Pilot
open Quiet (Beam)
open Quiet.Beam (Packet)
set_option Elab.async false

def west (x : Row) (t : Nat) (a : Int) := (run x t (a-1),run x t (a-2))

def skew (d : Nat) (p : Bool × Bool) := if p.1 then 0 else d
def vertical (p : Bool × Bool) := decide (p.1=p.2)

def mark (d : Nat) (p : Bool × Bool) (x : Row) (t : Nat) (a : Int) :=
  Packet x (t+skew d p) (a+↑(skew d p)) (vertical p)

variable {x : Row} {t r d : Nat} {a : Int} {b : Bool} {p : Bool × Bool}

theorem packet (h : Beam x t a b r) (hr : 6≤r) (v : Bool) :
    Packet x t a v ↔ b=true ∧ run x t (a-1)=true ∧ v=run x t (a-2) := by
  constructor
  · rintro ⟨f,g⟩
    have z := (h.bend hr).mp f
    have m := h.form hr f
    refine ⟨z.1,z.2,?_⟩
    cases v
    · exact (m.1.mp g).symm
    exact (m.2.mp g).symm
  rintro ⟨y,u,rfl⟩
  have f := (h.bend hr).mpr ⟨y,u⟩
  refine ⟨f,?_⟩
  have m := h.form hr f
  cases e : run x t (a-2)
  · exact m.1.mpr e
  exact m.2.mpr e

theorem invert (h : Beam x t a true r) (d : Nat) (hr : 2*d≤r) :
    west x (t+d) (a+↑d)=
      (run x t (a-1) ^^ decide (d%2=1), run x t (a-2) ^^ decide (d%2=1)) := by
  induction d with
  | zero => simp [west]
  | succ d ih =>
    have k := (h.drift d (by omega)).toggle
    have y := ih (by omega)
    rw [Nat.add_succ,Int.natCast_succ,←Int.add_assoc,west,k.1,k.2,
      show decide ((d+1)%2=1)=(!decide (d%2=1)) by
        by_cases e : d%2=1
        · rw [decide_eq_true e,decide_eq_false (show ¬(d+1)%2=1 by omega)];rfl
        rw [decide_eq_false e,decide_eq_true (show (d+1)%2=1 by omega)];rfl]
    rw [west,Prod.mk.injEq] at y
    rw [y.1,y.2]
    cases run x t (a-1) <;> cases run x t (a-2) <;> cases decide (d%2=1) <;> rfl

theorem exact (h : Beam x t a b r) (hr : 2*d+6≤r) (odd : d%2=1)
    (u : west x t a=p) : mark d p x t a ↔ b=true := by
  subst p
  let j := skew d (west x t a)
  have l : j≤d := by unfold j skew;split <;> omega
  rw [mark,packet (h.drift j (by omega)) (by omega)]
  refine ⟨And.left,fun g => ⟨g,?_⟩⟩
  subst b
  have z := invert h j (by omega)
  rw [west,Prod.mk.injEq] at z
  rw [z.1,z.2]
  simp only [j,skew,west,vertical]
  have law : ∀y z : Bool, (y ^^ decide ((if y then 0 else d)%2=1))=true ∧
      decide (y=z)=(z ^^ decide ((if y then 0 else d)%2=1)) := by
    intro y z;cases y <;> cases z <;> simp [odd]
  exact law _ _

theorem two_choices (h : Beam x t a b r) (hr : 2*d+6≤r) (odd : d%2=1) :
    ((∃v,Packet x t a v) ∨ (∃v,Packet x (t+d) (a+↑d) v) ↔ b=true) ∧
    ¬((∃v,Packet x t a v) ∧ (∃v,Packet x (t+d) (a+↑d) v)) := by
  have u := h.drift d (by omega)
  simp only [packet h (by omega),packet u (by omega),exists_eq',and_true,
    exists_and_left]
  cases b
  · simp
  have z := invert h d (by omega)
  simp only [odd,decide_true,Bool.xor_true,west,Prod.mk.injEq] at z
  rw [z.1]
  cases run x t (a-1) <;> simp

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Pilot
