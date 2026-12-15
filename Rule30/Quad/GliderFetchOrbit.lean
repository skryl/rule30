import Rule30.Quad.GliderFetchRead

/-! The signed input selects a record at the very first strobe.
Every record of smaller index then presents its own data at the
same relative cadence, with no change of input or intervention. -/
namespace Rule30.Quad.Glider.Fetch
open Branch (Block)
open Lamp.Block (total)
open Threshold (First signal)

def delay (n d e : Nat) := arrival n d+177744*(d-e)
def offset (d e : Nat) : Int := -54464*↑(d-e:Nat)

theorem schedule (w : Block) (m : Memory) (d e : Nat)
    (a : total w= -(d:Int)) (g : e≤d) :
    Tally.elapsed (Tally.program (code w m)) (slot w.length e)=delay w.length d e ∧
    address w.length e+↑(delay w.length d e)=offset d e-78 := by
  have b := Threshold.lowerBound w
  have z := (located w m e (by omega)).2
  have h := (Tally.offset (Tally.program (code w m)) (slot w.length e)).1
  unfold address offset delay arrival slot width Threshold.time Threshold.source at *
  constructor <;> omega

theorem first (w : Block) (m : Memory) (d : Nat) (a : total w= -(d:Int)) :
    First (input w m) (arrival w.length d) := by
  have b := Threshold.lowerBound w
  have z := (located w m d (by omega)).1
  obtain ⟨p,q⟩ := schedule w m d d a (Nat.le_refl _)
  simp only [delay,offset,Nat.sub_self,Nat.mul_zero,Nat.add_zero,
    Int.natCast_zero,Int.mul_zero] at p q
  rw [←p]
  apply Threshold.aligned (code w m) _ z.room.1 (by have := z.room;omega) _ z.trail
  rw [(totals _ _).1,p]
  exact q

theorem late (w : Block) (m : Memory) (a : 0<total w) : ¬Threshold.seen (input w m) := by
  have h := totals w m
  apply Threshold.delayed (w:=code w m) (by unfold width at h;omega)
  change 84≤total (code w m)
  omega

theorem follows (w : Block) (m : Memory) (d e : Nat) (a : total w= -(d:Int)) (g : e≤d) :
    Display (input w m) (delay w.length d e) (offset d e) (m e) := by
  have b := Threshold.lowerBound w
  obtain ⟨p,q⟩ := schedule w m d e a g
  rw [←p]
  apply display (located w m e (by omega)).1
  rw [(totals _ _).1,p]
  exact q

theorem selected (w : Block) (m : Memory) (d : Nat) (a : total w= -(d:Int)) :
    First (input w m) (arrival w.length d) ∧
    Display (input w m) (arrival w.length d) 0 (m d) := by
  refine ⟨first w m d a,?_⟩
  simpa [delay,offset] using follows w m d d a (Nat.le_refl _)

def report (x : Row) := ∃ t,First x t ∧ run x (t+4946) (-1561)=true

theorem readout (w : Block) (m : Memory) :
    report (input w m) ↔ total w≤0 ∧ (m (-total w).toNat).value=true := by
  by_cases g : total w≤0
  · obtain ⟨u,v⟩ := selected w m (-total w).toNat (by omega)
    have h := v.answer
    rw [show (0:Int)-1561= -1561 by omega] at h
    constructor
    · rintro ⟨t,a,b⟩
      rw [Threshold.single a u,h] at b
      exact ⟨g,b⟩
    exact fun e => ⟨_,u,h.trans e.2⟩
  constructor
  · rintro ⟨t,a,_⟩
    exact False.elim (late w m (by omega) ⟨t,a.1⟩)
  exact fun e => False.elim (g e.1)

def bits (v : Nat → Bool) : Memory := fun i => ⟨!v i,false,true,true⟩

theorem lookup (w : Block) (v : Nat → Bool) :
    report (input w (bits v)) ↔ total w≤0 ∧ v (-total w).toNat=true := by
  rw [readout]
  simp [bits,Record.value,Record.control,Tally.answer]

end Rule30.Quad.Glider.Fetch
