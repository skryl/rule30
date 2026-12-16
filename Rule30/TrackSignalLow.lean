import Rule30.TrackSignalLegal
import Rule30.CompassQueueBinary

namespace Rule30.TrackSignal
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine Stops)
open Track (machine thin)
set_option maxRecDepth 8192
set_option Elab.async false

/-! A nonempty tape differs from zero before bit 14 of its
bijective binary body. No input length bound is needed. -/
open Rotor.Front.Pair.Compass.Queue.Binary (body)

theorem trailing {d : Nat} {w : Word} (h : Safe d w) :
    ∃r n, d+r≤12 ∧ body w+1=2^r*(2*n+1) := by
  induction w generalizing d with
  | nil =>
    change d≤9 at h
    exact ⟨0,0,by omega,rfl⟩
  | cons b w ih =>
    cases b
    · obtain ⟨r,n,l,e⟩ := ih (d:=d+1) h
      refine ⟨r+1,n,by omega,?_⟩
      rw [body,Bool.toNat_false,Nat.pow_succ',Nat.mul_assoc,←e];omega
    refine ⟨0,body w+1,h.1,?_⟩
    rw [body,Bool.toNat_true,Nat.pow_zero,Nat.one_mul];omega

theorem low {w : Word} (h : Legal w) (q : w≠[]) :
    ∃r n, r<14 ∧ body w=2^r*(2*n+1) := by
  obtain ⟨d,e⟩ := h
  cases w with
  | nil => exact (q rfl).elim
  | cons a w =>
    cases a
    · exact ⟨0,body w,by decide,by rw [body,Bool.toNat_false,Nat.pow_zero,Nat.one_mul];omega⟩
    obtain ⟨r,n,l,v⟩ := trailing (d:=0) (w:=w) e.2
    refine ⟨r+1,n,by omega,?_⟩
    rw [body,Bool.toNat_true,Nat.pow_succ',Nat.mul_assoc,←v];omega

theorem residue {w : Word} (h : Legal w) :
    body w%2^14=0 ↔ w=[] := by
  constructor
  · intro g
    by_cases a : w=[]
    · exact a
    obtain ⟨r,n,l,e⟩ := low h a
    have q := Nat.dvd_trans (Nat.pow_dvd_pow 2 l) (Nat.dvd_of_mod_eq_zero g)
    rw [e,Nat.pow_succ] at q
    have z := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) q
    omega
  rintro rfl
  rfl

theorem stopped {P : Word} (p : P≠[]) (w : Word) (j : Nat) :
    body (atRank P w j).tape%2^14=0 ↔ CTS.halted (atRank P w j) :=
  residue (legal p w j)

end Rule30.TrackSignal
