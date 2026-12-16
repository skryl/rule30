import Rule30.QueueVetoUniformLoad

/-! The source tape occupies one slot in a fixed age interval.
Only the simulation proof identifies this slot. -/
namespace Rule30.QueueVeto.Frontier.Uniform
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition

variable (w : Word) (b : Bool)

def slot := entry w b-epoch w.length

theorem costs : epoch w.length<entry w b ∧ entry w b<2*epoch w.length := by
  have a := Queue.Binary.bounds (data w b)
  rw [size] at a
  have d : ∃ u, data w b=false::u := by
    obtain ⟨m,z⟩ := Nat.exists_eq_succ_of_ne_zero
      (show frontPad w.length≠0 by unfold frontPad pad;omega)
    exact ⟨_,by rw [data,Parity.copies,z,List.replicate_succ,List.cons_append]⟩
  obtain ⟨u,h⟩ := d
  have z := size w b
  rw [h,List.length_cons] at z
  have p := (Queue.Binary.bounds u).2
  rw [z] at p
  rw [entry,age,Nat.pow_zero,Nat.one_mul,epoch,Nat.pow_succ]
  refine ⟨by omega,?_⟩
  rw [h,body]
  simp only [Bool.toNat_false]
  omega

theorem aligned :
    epoch w.length+slot w b=entry w b ∧ 0<slot w b ∧ slot w b<epoch w.length := by
  have := costs w b
  unfold slot
  omega

theorem space : (epoch w.length).log2=(entry w b).log2 := by
  have h := costs w b
  have p := (initialCost w b).1
  have d : length w.length+1≤(entry w b).log2 :=
    (Nat.le_log2 (by omega)).mpr (Nat.le_of_lt h.1)
  have g : (entry w b).log2<length w.length+1+1 := by
    rw [Nat.log2_lt (by omega),Nat.pow_succ']
    exact h.2
  rw [epoch,Nat.log2_two_pow]
  omega

theorem schedule :
    launch w.length=slot w b+beginAt w b ∧
    arrival w.length=slot w b+(fixed w b).tick ∧
    reportAt w.length=slot w b+report fixed w b ∧
    shift w.length=site fixed w b+↑(slot w b) := by
  have h := aligned w b
  have q := startCost w b
  have g := (blind w b).2
  unfold launch arrival reportAt report shift hubAt site station Copper.port
  change _ ∧ _ ∧ _ ∧
    cut w.length-31+↑(arrival w.length)-41*↑(links w.length)=
      cut w.length-31+↑(fixed w b).tick-41*↑(links w.length)+↑(slot w b)
  unfold base at q
  unfold arrival
  omega

end Rule30.QueueVeto.Frontier.Uniform
