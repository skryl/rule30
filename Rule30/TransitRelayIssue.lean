import Rule30.TransitRelayRead

/-!
At the common continuation a single 5-cell observation detects
the command to increment the high register. All lower suffixes
have an exact access criterion stated using physical probes.
The same gate output is written again at the crossing when the
scan visits its ray.
-/
namespace Rule30.Transit.Relay
open Ruler (frame)
open HeadContact (Reaches)

def signal (x : Row) := x 4 && !x 3 && !x 2 && !x 1 && !x 0

variable {x : Row} {d : Bits}

theorem Merged.controls (h : Merged x d) :
    let y := frame x 3
    y 4=true ∧ y 3= !d.u ∧ y 2=false ∧ y 1=d.v ∧ y 0=(d.t ^^ d.u ^^ d.v) := by
  dsimp only
  rw [h.issue.cell 4 (by decide),h.issue.cell 3 (by decide),h.issue.cell 2 (by decide),
    h.issue.cell 1 (by decide),h.issue.cell 0 (by decide)]
  clear h
  obtain ⟨u,v,t⟩ := d
  decide +revert +kernel

theorem Merged.signal (h : Merged x d) : Relay.signal (frame x 3)=d.go := by
  obtain ⟨a,b,c,e,t⟩ := h.controls
  rw [Relay.signal,a,b,c,e,t]
  exact (show ∀ u v w : Bool,
    (true && !(!u) && !false && !v && !(w ^^ u ^^ v))=(u && !v && w) by decide) _ _ _

theorem Merged.armed (h : Merged x d) :
    Reaches (frame x 3) 4 4 ↔ d.active=true := by
  obtain ⟨a,b,c,e,_⟩ := h.controls
  rw [HeadContact.reaches_iff a]
  constructor
  · intro r
    have hi : frame x 3 3=false := r _ (by decide) (by decide)
    have lo : frame x 3 1=false := r _ (by decide) (by decide)
    simp [Bits.active,← e,lo,show d.u=true by rw [b] at hi;simpa using hi]
  intro on j lo hi
  simp only [Bits.active,Bool.and_eq_true,Bool.not_eq_true'] at on
  rcases show j=1 ∨ j=2 ∨ j=3 by omega with rfl|rfl|rfl
  · exact e.trans on.2
  · exact c
  rw [b,on.1];rfl

theorem Merged.delivers (h : Merged x d) (on : d.active=true) :
    frame x 3 0= !d.t ∧ HeadContact.write (frame x 3) 4 4=d.t := by
  have p := h.controls.1
  have c := (HeadContact.reaches_iff p).mp (h.armed.mpr on)
  have z : frame x 3 0= !d.t := by
    simp only [Bits.active,Bool.and_eq_true,Bool.not_eq_true'] at on
    rw [h.controls.2.2.2.2,on.1,on.2]
    simp
  have w : HeadContact.write (frame x 3) 4 4= !(frame x 3 0) := c.complement p (by decide)
  exact ⟨z,by rw [w,z,Bool.not_not]⟩

theorem Bits.last (d : Bits) : d.go=true ↔ d.slot=7 := by
  obtain ⟨u,v,t⟩ := d
  decide +revert +kernel

namespace State
variable (s : State) (g : Gate)

theorem control : signal (s.scan g)=(s.out g).go := (s.ready g).merge.signal

theorem change : (s.next g).high=s.high+(signal (s.scan g)).toNat := by
  rw [s.control];rfl

def visit (i : Nat) := Reaches (s.scan g) 4 (clock.distance (i+3))

theorem visited (i : Nat) :
    s.visit g i ↔ signal (s.scan g)=true ∧ 2^i ∣ s.high+1 := by
  rw [visit,s.installed]
  change Reaches (clock.phase (s.rank g+1)) clock.site _ ↔ _
  rw [clock.scheduled,← s.installed,s.control,Bits.last,
    show 2^(i+3)=8*2^i by rw [Nat.pow_add,Nat.mul_comm]]
  have small := (s.out g).small
  have a (h : (s.out g).slot=7) : s.rank g+1=8*(s.high+1) := by rw [rank,h];omega
  constructor
  · intro u
    have b : 8∣s.rank g+1 := Nat.dvd_trans (Nat.dvd_mul_right ..) u
    have c : (s.out g).slot=7 := by rw [rank,Nat.dvd_iff_mod_eq_zero] at b;omega
    rw [a c] at u
    exact ⟨c,Nat.dvd_of_mul_dvd_mul_left (by decide) u⟩
  rintro ⟨c,h⟩
  rw [a c]
  exact Nat.mul_dvd_mul_left 8 h

/-- At every address this one physical scan decides exactly
whether its complete higher quotient increments or stays put. -/
theorem suffix (i : Nat) :
    ((s.next g).high/2^i=s.high/2^i+1 ↔ s.visit g i) ∧
    (¬s.visit g i → (s.next g).high/2^i=s.high/2^i) := by
  rw [s.change,s.visited]
  cases signal (s.scan g) with
  | false => simp
  | true =>
    simp only [Bool.toNat_true,Nat.succ_div,true_and]
    split <;> simp_all

end State
end Rule30.Transit.Relay
