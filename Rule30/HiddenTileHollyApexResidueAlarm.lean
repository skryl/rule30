import Rule30.HiddenTileHollyApexResidueMachine

/-! A single stationary trigger, with no external start, length or
phase parameter. Every intermediate phase-five read is vetoed by
the next launch's blank interval. The final launch has returned
to the periodic exterior at the same seven sample times. -/
namespace Rule30.TagRelay.Apex.Bank.Residue
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Rotor.Front.Pair.Compass (bit)
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

def alarm (x : Row) (t : Nat) := Beacon.Long.test 42 false x t ∧
  ∃j : Fin 7,run x (t+38111+j.val) sensor=true

variable {x : Row} {cs : List Command} {i : Nibble} {k : Nat}

theorem alarm_shift (x : Row) (t j : Nat) :
    alarm x (t+j) ↔ alarm (run x t) j := by
  unfold alarm
  rw [Beacon.Long.shift]
  simp only [←run_add,Nat.add_assoc]

private theorem seven (s : Int) : ∃j : Fin 7,bit (s+10*↑j.val)=true := by
  have z : ∀r : Fin 101,¬∀j : Fin 7,bit (↑r.val+10*↑j.val)≠true := by decide +kernel
  apply Classical.byContradiction
  intro h
  apply z ⟨(s%101).toNat,by omega⟩
  intro j a
  exact h ⟨j,(bit.same (by simp only;omega)).trans a⟩

theorem ending (g : Ready x (Selvedge.finish k) i) (l : 101≤k) (h : k≤201) :
    Beacon.Long.Frame 42 x (Selvedge.offset k) i :=
  Beacon.Long.ending g (by unfold Beacon.Long.length;omega) (by omega)

theorem last (g : Ready x (Selvedge.finish k) i) (l : 101≤k) (h : k≤201) (t : Nat) :
    alarm x t ↔ t=2109 ∧ i=5 := by
  rw [alarm,Beacon.Long.last g (ending g l h)]
  constructor
  · exact fun a => a.1.symm
  rintro ⟨rfl,rfl⟩
  refine ⟨⟨rfl,rfl⟩,?_⟩
  have bound : Selvedge.offset k+662≤40220 := by unfold Selvedge.offset;omega
  obtain ⟨j,e⟩ := seven (-165+10*↑(40220-Selvedge.offset k-662:Nat))
  refine ⟨j,?_⟩
  rw [show 2109+38111+j.val=Selvedge.offset k+(40220+j.val-Selvedge.offset k) by omega,
    Selvedge.last g,Selvedge.quiet,if_neg (by omega)]
  exact (bit.same (by omega)).trans e

theorem blank (g : Ready x (Sequence.lay cs (Selvedge.finish k)) i)
    (l : 101≤k) (h : k≤201) (f : ∀c∈cs,Safe c) : Beacon.Blank x := by
  cases cs with
  | nil => exact (ending g l h).blank
  | cons c cs => exact ((f c (by simp)).1 g).blank

theorem endOnly (g : Ready x (Sequence.lay cs (Selvedge.finish k)) i)
    (l : 101≤k) (h : k≤201) (f : ∀c∈cs,Safe c) (t : Nat) :
    alarm x t ↔ t=Sequence.size cs+2109 ∧ Sequence.eval cs i=5 := by
  induction cs generalizing x i t with
  | nil => exact last g l h t
  | cons c cs ih =>
    have z := c.send (y:=Sequence.lay cs (Selvedge.finish k)) g
    have tail : ∀u∈cs,Safe u := fun u a => f u (by simp [a])
    obtain ⟨e,a,b⟩ := f c (by simp)
    rw [Sequence.size,Sequence.eval]
    by_cases u : t<c.cost
    · refine iff_of_false ?_ (by omega)
      rintro ⟨r,⟨j,w⟩⟩
      have y := blank z l h tail
      have p := ((e g).exact y false u).mp r
      rw [show t+38111+j.val=c.cost+(t+38111+j.val-c.cost) by omega,
        run_add,y _ (by omega) (by omega)] at w
      contradiction
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt u)
    rw [alarm_shift,ih z tail,Nat.add_assoc,Nat.add_left_cancel_iff]

end Rule30.TagRelay.Apex.Bank.Residue
