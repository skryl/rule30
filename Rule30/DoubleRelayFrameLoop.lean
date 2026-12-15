import Rule30.DoubleRelayFrameContact

/-!
Every debit and credit frame takes exactly 143 ticks and preserves
the low bit. The last credit hands that bit directly to the first
debit or remainder of the next level.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Frame
open Wire (At Tape site flow)
open Fixed (Bits Clear)
open Blocks (Program Report)

def delay (w : Nat) := 143*(2^w-1)
def turn (w : Nat) := delay w+143+delay w
def elapsed : Bits → Bits → Nat
  | [],_ => 0
  | _::p,bs => turn (p++bs).length+elapsed p bs

theorem neutral (p : List Role) (e : Role.bias true ∉ p) : Clear (deck p) := by
  induction p with
  | nil => exact fun _ => rfl
  | cons r p ih =>
    simp only [List.mem_cons,not_or] at e
    intro q
    change flow (r.record++deck p) q=q
    rw [joined,ih e.2,action]
    cases r with
    | debit b | credit b => cases b <;> cases q <;> rfl
    | last | judge => cases q <;> rfl
    | bias b =>
      cases b
      · cases q <;> rfl
      exact False.elim (e.1 rfl)

theorem clear (bs : Bits) (j : Nat) :
    Role.bias true ∉ debit bs j ∧ Role.bias true ∉ credit bs j := by
  induction bs generalizing j with
  | nil => simp [debit,credit]
  | cons b bs ih =>
    have a := ih (2*j)
    rw [credit]
    split <;> simp [debit,a]

theorem clock (bs : Bits) :
    13*(deck (debit bs 1)).length=delay bs.length ∧
    13*(deck (credit bs 1)).length=delay bs.length := by
  obtain ⟨a,v⟩ := strip bs 1 (by decide)
  rw [Nat.one_mul] at a
  rw [length,length,v,delay]
  omega

variable {m : Nat} {x : Row} {q b : Bool} {p : List Role} {bs : Bits}

theorem debitRun (h : At m x (deck (plan (b::bs))) q) :
    At m (run x (delay bs.length)) (body b bs) q := by
  have e : deck (plan (b::bs))=deck (debit bs 1)++body b bs := by
    rw [unfoldPlan]
    exact List.flatMap_append
  rw [e] at h
  have v := consume h
  rw [(clock bs).1,neutral _ (clear bs 1).1 q] at v
  exact v

theorem creditRun (h : At m x (deck (suffix bs)) q) :
    At m (run x (delay bs.length)) (deck (plan bs)) q := by
  have e : deck (suffix bs)=deck (credit bs 1)++deck (plan bs) := List.flatMap_append
  rw [e] at h
  have v := consume h
  rw [(clock bs).2,neutral _ (clear bs 1).2 q] at v
  exact v

theorem resume (h : At m x (deck (plan (b::bs))) q) :
    At m (run x (turn bs.length)) (deck (plan bs)) (mix b q) := by
  have a := (pass (debitRun h)).copy
  rw [←run_add,←run_add] at a
  rw [turn,run_add]
  exact creditRun a

theorem walk (pre : Bits) (h : At m x (deck (plan (pre++bs))) q) :
    At m (run x (elapsed pre bs)) (deck (plan bs)) (mix (tm (value pre)) q) := by
  induction pre generalizing x q with
  | nil => rw [value,tm,dif_pos rfl];exact h
  | cons b pre ih =>
    rw [List.cons_append] at h
    rw [elapsed,run_add,Fixed.addBit,commute b (tm (value pre)),assoc]
    exact ih (resume h)

theorem reenter (v : Peak bs) (h : At m x (deck (plan bs)) q) :
    Fixed.sim.Rel (begin 0 (sum (value bs) q)) x ∧
    ∃ rs : List Report,
      Observed x (site m (width bs.length)) (count bs.length) rs ∧
      Program (begin 0 (sum (value bs) q)) rs (final (mix (tm (value bs)) q)) := by
  cases bs with
  | nil => exact False.elim (v.nonempty rfl)
  | cons b bs =>
    have e : bs=[] ∨ Peak bs := by
      cases v with
      | one => exact .inl rfl
      | more _ p => exact .inr p
    have a := source e h
    have z := clocked e h
    rw [show mix (tm (value (b::bs))) q=tm (value (q::b::bs)) by
      rw [Fixed.addBit q,commute]]
    rw [show sum (value (b::bs)) q=value (q::b::bs) by change _=q.toNat+2*value (b::bs);unfold sum;omega]
    exact ⟨a,z⟩

theorem returned (v : Peak bs) (h : At m x (body b bs) q) :
    let t := delay bs.length
    let s := site m (width bs.length)
    let r := mix b q
    let y := run x (143+t)
    let z := run (cut (head m bs) x) (15+t)
    y s=r ∧ z s=(!r) ∧
      Fixed.sim.Rel (begin 0 (sum (value bs) r)) y ∧
      Fixed.sim.Rel (begin 0 (sum (value bs) (!r))) z ∧
      (∃ rs : List Report, Observed y s (count bs.length) rs ∧
        Program (begin 0 (sum (value bs) r)) rs (final (mix (tm (value bs)) r))) ∧
      (∃ rs : List Report, Observed z s (count bs.length) rs ∧
        Program (begin 0 (sum (value bs) (!r))) rs (final (!mix (tm (value bs)) r))) := by
  have a := creditRun (pass h).copy
  have d := creditRun (forced h).copy
  rw [←run_add,←run_add,←Nat.add_assoc] at a d
  have c := a.bit
  have g := d.bit
  rw [exactSize] at c g
  have t := reenter v d
  rw [complement] at t
  exact ⟨c,g,(reenter v a).1,t.1,(reenter v a).2,t.2⟩

end Rule30.Two.Feedback.Five.Watch.Fold.Frame
