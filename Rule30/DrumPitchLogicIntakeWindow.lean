import Rule30.DrumPitchLogicIntake

/-! A long transport with no pin or sampled lamp emissions.
The proof consumes exactly seven cells of known eastern data per
13-tick command, leaving the 20-cell interface for the next card. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Window
open DrumMirror.Rail (Held simulate bump move_none go_none shifted)
open Packet Plan.Packed
open Recurrent (frame frame_add)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def runPrefix (qs : List Nat) (z : Nat) := simulate z qs (List.replicate qs.length none)

theorem march {x : Row} {qs ys : List Nat} {n z : Nat}
    (h : Held x (qs++ys) n z) (ok : qs.all safe=true) (r : 7*qs.length≤n) :
    Held (frame x qs.length) ys (n-7*qs.length) (runPrefix qs z) := by
  have t := h.go ok r (List.replicate qs.length none) (List.length_replicate ..)
  rw [go_none] at t
  exact t

def check (u : Data) : Nat → List Nat → Nat → Bool
  | _,[],z => agree 20 z (entry u)
  | k,a::b::c::qs,z =>
    let y := bump a z none
    !(evolve y 4).testBit 8 && (!watch k || !(evolve y 12).testBit 0) &&
      check u (k+1) qs (bump c (bump b y none) none)
  | _,_,_ => false

def Silent (x : Row) (k n : Nat) := ∀i,i<n → Penta.Tern.pin x i=false ∧
  (watch (k+i)=true → Penta.Tern.lamp x i=false)

theorem sound {x : Row} {u : Data} {n k z : Nat} {qs ys : List Nat}
    (h : Held x (qs++ys) (20+21*n) z) (l : qs.length=3*n) (ok : qs.all safe=true)
    (v : check u k qs z=true) :
    Held (stepBy x n) ys 20 (entry u) ∧ Silent (film x) k n := by
  induction n generalizing x k z qs with
  | zero =>
    rw [Nat.mul_zero,List.length_eq_zero_iff] at l
    subst qs
    rw [stepBy_zero]
    exact ⟨⟨h.tape,h.data.replace (by decide) v⟩,fun i hi => False.elim (by omega)⟩
  | succ n ih =>
    obtain _ | ⟨a,qs⟩ := qs
    · rw [List.length_nil] at l;omega
    obtain _ | ⟨b,qs⟩ := qs
    · rw [List.length_cons,List.length_nil] at l;omega
    obtain _ | ⟨c,qs⟩ := qs
    · rw [List.length_cons,List.length_cons,List.length_nil] at l;omega
    simp only [List.length_cons] at l
    simp only [List.all_cons,Bool.and_eq_true] at ok
    rw [check,Bool.and_eq_true,Bool.and_eq_true] at v
    rw [List.cons_append,List.cons_append,List.cons_append] at h
    have t := h.next ok.1 (by omega) none
    rw [move_none] at t
    have w := t.next ok.2.1 (by omega) none
    rw [move_none] at w
    have r := w.next ok.2.2.1 (by omega) none
    rw [move_none,←frame_add,←frame_add,show 20+21*(n+1)-7-7-7=20+21*n by omega] at r
    obtain ⟨g,d⟩ := ih r (by omega) ok.2.2.2 v.2
    have e : frame x (1+1+1)=stepBy x 1 := rfl
    rw [e,←stepBy_add,Nat.add_comm 1] at g
    rw [e,place] at d
    refine ⟨g,?_⟩
    intro i hi
    cases i with
    | zero =>
      constructor
      · have p := t.data.after (m:=9) 4 (by omega)
        rw [Penta.Tern.pin,zero,atStart,DrumMirror.Rail.shift]
        exact (p 8 (by decide)).symm.trans (by simpa using v.1.1)
      intro f
      rw [Nat.add_zero] at f
      have p := t.data.after (m:=1) 12 (by omega)
      rw [←atLamp,zero,atStart,Socket.read,shifted,←run_add]
      exact (p 0 (by decide)).symm.trans (by simpa [f] using v.1.2)
    | succ i =>
      have z := d i (by omega)
      rw [Penta.Tern.pin,←compose,←atLamp,←compose,show k+1+i=k+(i+1) by omega] at z
      rw [Penta.Tern.pin,←atLamp,show i+1=1+i by omega]
      rw [show k+(1+i)=k+(i+1) by omega]
      exact z

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Window
