import Rule30.PentaTollEastStrikeGridFifoOrderScript

/-! Positive-duration source transitions with a physical head on
every live start. Silent optional slots can lengthen an interval but
never supply an extra source command. A repeating 10 tape grows by
one pair every two commands and uses the protected field forever. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 690

abbrev pair := [true,false]
def even (n : Nat) := config false (copies pair (n+1))
def odd (n : Nat) := config true (false::copies pair (n+2))

theorem twiceWord (n : Nat) : copies U n=copies pair (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies,ih,Nat.mul_succ]
    rfl

theorem evenNext (n : Nat) : CTS.next (even n)=odd n := by
  rw [even,copies]
  change CTS.next (config false (true::false::copies pair n))=_
  rw [one]
  have e : put false true=copies pair 2 := rfl
  rw [e,List.cons_append,←combine]
  rfl

theorem oddNext (n : Nat) : CTS.next (odd n)=even (n+1) := by
  rw [odd,one,show put true false=[] by rfl,List.append_nil]
  rfl

def Still (x : Row) (d : Nat) := ∀t,t<d → ¬Plate.alarm.fires (run x t)
def Pulse (x : Row) (b : Bool) := ∀k : Nat,Growth.read (run x (7*k))=(b ^^ decide (k%2=1))

inductive Journey : CTS.Config program → Row → Prop where
  | stop (p : Bool) {x} : Plate.alarm.eventually x → Journey (config p []) x
  | even (n : Nat) {x} : Pulse x true → ¬Plate.alarm.eventually x → Journey (Order.even n) x
  | odd (n : Nat) {x} : Pulse x false → ¬Plate.alarm.eventually x → Journey (Order.odd n) x
  | step {p b : Bool} {w x d} :
      Growth.read x=b → 0<d → Still x d →
      Journey (config (!p) (w++put p b)) (run x d) → Journey (config p (b::w)) x

def Ready (c : CTS.Config program) (x : Row) := ∃d,Still x d ∧ Journey c (run x d)

variable {x y : Row} {p q b : Bool} {u v w : Word} {d : Nat} {c : CTS.Config program}

theorem Pulse.shift (h : Pulse x b) : Pulse (run x 7) (!b) := by
  intro k
  rw [←run_add,show 7+7*k=7*(k+1) by omega,h,show decide ((k+1)%2=1)=(!decide (k%2=1)) by
    apply Bool.eq_iff_iff.mpr;simp;omega]
  cases b <;> cases decide (k%2=1) <;> rfl

theorem Pulse.now (h : Pulse x b) : Growth.read x=b := by
  have e := h 0
  simpa [run] using e

theorem silentForever (h : ¬Plate.alarm.eventually x) (t : Nat) :
    ¬Plate.alarm.eventually (run x t) ∧ Still x t := by
  constructor
  · rintro ⟨i,z⟩
    exact h ⟨t+i,by rw [run_add];exact z⟩
  exact fun i _ z => h ⟨i,z⟩

theorem Still.add (h : Still x d) {e : Nat} (g : Still (run x d) e) : Still x (d+e) := by
  intro t l
  by_cases a : t<d
  · exact h t a
  rw [←Nat.add_sub_of_le (show d≤t by omega),run_add]
  exact g _ (by omega)

theorem prepared (h : Journey c x) : Ready c x := ⟨0,fun _ l => False.elim (by omega),h⟩

theorem wait (h : Still x d) (g : Ready c (run x d)) : Ready c x := by
  obtain ⟨e,j,b⟩ := g
  exact ⟨d+e,h.add j,by rw [run_add];exact b⟩

theorem enter (h : Growth.read x=b) (z : Still x 524288)
    (g : Ready (config (!p) (w++put p b)) (run x 524288)) : Journey (config p (b::w)) x := by
  obtain ⟨d,a,t⟩ := g
  exact .step h (by omega : 0<524288+d) (z.add a) (by rw [run_add];exact t)

theorem head (h : Journey c x) (g : ¬CTS.halted c) : Growth.read x=c.tape.headD false := by
  cases h with
  | stop => exact False.elim (g rfl)
  | even _ p _ => exact p.now
  | odd _ p _ => exact p.now
  | step p _ _ _ => exact p

def simulation : Simulation (@CTS.next program) (@CTS.halted program) Plate.alarm where
  Rel := Journey
  finish := by
    intro c x h g
    cases h with
    | stop _ a => exact a
    | even n _ _ => change copies pair (n+1)=[] at g;rw [copies] at g;contradiction
    | odd => contradiction
    | step => contradiction
  advance := by
    intro c x h g
    cases h with
    | stop => exact False.elim (g rfl)
    | even n p a =>
      rw [evenNext]
      exact ⟨7,by decide,.odd n p.shift (silentForever a _).1,(silentForever a _).2⟩
    | odd n p a =>
      rw [oddNext]
      exact ⟨7,by decide,.even (n+1) p.shift (silentForever a _).1,(silentForever a _).2⟩
    | step _ l s j =>
      rw [one]
      exact ⟨_,l,j,s⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order
