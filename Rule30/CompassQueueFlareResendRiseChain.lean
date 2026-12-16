import Rule30.CompassQueueFlareResendRiseResult

/-! Iterated extensions preserve the fixed alarm and the two-phase retry guarantee on the original orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Rise

open Center (word_bit)
open Center.Reverse (word short)
open Center.Masks (full pre zeroes repeatBlock pre_step repeat_bit zeroes_bit full_bit)
open Port (Rest Waiting doubleLow firstDouble)
set_option Elab.async false
variable {x : Row} {a : Int} {j k n t u : Nat}

variable {r s m : Nat}

inductive Chain (x : Row) (n : Nat) : Nat → Nat → Prop
  | start (h : Rest x (site n)) : Chain x n 0 0
  | step {k t s : Nat} (p : Chain x n k t) (u : Neutral (run x t) (n+k))
      (w : s=29 ∨ s=40) (d : nextAt (run x t) (n+k) s) :
      Chain x n (k+1) (t+s)

theorem Chain.bounds (p : Chain x n k t) : 29*k≤t ∧ t≤40*k := by
  induction p with
  | start => omega
  | step p u w d ih => omega

theorem Chain.source (p : Chain x n k t) : Rest x (site n) := by
  induction p with
  | start h => exact h
  | step _ _ _ _ ih => exact ih

theorem Chain.rest (p : Chain x n k t) : Rest (run x t) (site (n+k)) := by
  cases p with
  | start h => exact h
  | step p u w d =>
    rw [run_add,←Nat.add_assoc]
    exact d

theorem Chain.later (p : Chain x n k t) (u : Neutral (run x t) (n+k)) :
    Chain x n (k+1) (t+29) ∨ Chain x n (k+1) (t+40) := by
  rcases advance p.rest u with z|z
  · exact .inl (.step p u (.inl rfl) z)
  exact .inr (.step p u (.inr rfl) z)

theorem Chain.quiet (p : Chain x n k t) : ∀ i<t,¬lit (run x i) := by
  induction p with
  | start => intro i hi;omega
  | @step k t s p u w d ih =>
    intro i hi
    by_cases l : i<t
    · exact ih i l
    have v := (u.stage p.rest (t:=i-t) (by omega)).1.quiet
      (by unfold site;omega) (by unfold site;omega)
    rw [←run_add,Nat.add_sub_of_le (by omega)] at v
    exact v

theorem Chain.first (p : Chain x n k t) :
    Flare.first x (t+r) ↔ Flare.first (run x t) r := by
  constructor
  · intro h
    rw [Flare.first,←run_add]
    exact ⟨h.1,fun i l => by rw [←run_add];exact h.2 _ (by omega)⟩
  intro h
  rw [Flare.first,run_add]
  refine ⟨h.1,?_⟩
  intro i l
  by_cases v : i<t
  · exact p.quiet i v
  rw [←Nat.add_sub_of_le (by omega : t≤i),run_add]
  exact h.2 _ (by omega)

theorem Chain.breaks (p : Chain x n k t) :
    Column.Heartbeat.breaks x (t+r) ↔ Column.Heartbeat.breaks (run x t) r := by
  rw [Column.Heartbeat.first_miss p.source.ready.armed,
    Column.Heartbeat.first_miss p.rest.ready.armed,Nat.add_assoc,p.first]

theorem Chain.clock (p : Chain x n k t) :
    Column.Heartbeat.intact x ↔ Column.Heartbeat.intact (run x t) := by
  rw [Column.Heartbeat.exact_clock p.source.ready.armed,
    Column.Heartbeat.exact_clock p.rest.ready.armed]
  constructor
  · rintro e ⟨r,u⟩
    rw [←run_add] at u
    exact e ⟨_,u⟩
  rintro e ⟨r,u⟩
  by_cases l : r<t
  · exact p.quiet r l u
  rw [←Nat.add_sub_of_le (by omega : t≤r),run_add] at u
  exact e ⟨_,u⟩

theorem Chain.caught (p : Chain x n k t)
    (v : Port.firstPulse (run x t) (site (n+k)) r) :
    Column.Heartbeat.breaks x (t+r+30+26*(n+k)) := by
  rw [show t+r+30+26*(n+k)=t+(r+30+26*(n+k)) by omega,
    p.breaks,Column.Heartbeat.first_miss p.rest.ready.armed,p.rest.delay]
  exact ⟨r,v,by omega⟩

theorem Chain.retry (p : Chain x n k t)
    (g : opened (run x t) (site (n+k)) j)
    (l : t+(11*j+9)≤r) (b : r<s)
    (q : Train.packet (run x r) (site (n+k)))
    (v : Train.packet (run x s) (site (n+k))) (d : (s-r)%11≠0) :
    ∃ i≤s+31+26*(n+k),Column.Heartbeat.breaks x i := by
  have u := Train.receives p.rest g (u:=r-t) (t:=s-t) (by omega) (by omega)
    (by rw [←run_add,Nat.add_sub_of_le (by omega)];exact q)
    (by rw [←run_add,Nat.add_sub_of_le (by omega)];exact v)
    (by rw [show s-t-(r-t)=s-r by omega];exact d)
  obtain ⟨i,e,f⟩ := u
  exact ⟨t+i,by omega,p.breaks.mpr f⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Rise
