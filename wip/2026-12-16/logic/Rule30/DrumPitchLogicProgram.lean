import Rule30.DrumPitchLogicTable

/-! Concatenation preserves the full register and proves every pin and both requested lamp columns on the unmodified orbit. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Penta

def codes : Ops → List Nat
  | [] => []
  | q::qs => cmd q++codes qs

def watched (i : Nat) := decide (i%5=2 ∨ i%5=4)
def value (u : Data) (i : Nat) := front u && decide (rear u=decide (i%5=2))

def verify (u : Data) (goal : Label) : Nat → Ops → Label → Bool
  | _,[],s => decide (s=goal)
  | i,q::qs,s =>
    let b := link q s
    b.ok && !b.pin && (!watched i || decide (b.lamp=value u i)) &&
      verify u goal (i+1) qs b.next

def Trace (x : Row) (k n : Nat) (u : Data) :=
  ∀ i,i<n → Tern.pin (film x) i=false ∧
    (watched (k+i)=true → Tern.lamp (film x) i=value u (k+i))

theorem length (qs : Ops) : (codes qs).length=3*qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => rw [codes,List.length_append,size,ih,List.length_cons];omega

theorem append (a b : Ops) : codes (a++b)=codes a++codes b := by
  induction a with
  | nil => rfl
  | cons q a ih => rw [List.cons_append,codes,ih,codes,List.append_assoc]

variable {x : Row} {ys : List Nat} {s t : Label} {ps : Ops} {u : Data} {k : Nat}

theorem execute (h : Held x (codes ps++ys) 20 (word s)) (v : verify u t k ps s=true) :
    Held (stepBy x ps.length) ys 20 (word t) ∧ Trace x k ps.length u := by
  induction ps generalizing x k s with
  | nil =>
    rw [verify,decide_eq_true_eq] at v
    subst s
    rw [List.length_nil,stepBy_zero]
    exact ⟨h,fun i hi => False.elim (by omega)⟩
  | cons q ps ih =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at v
    rw [codes,List.append_assoc] at h
    obtain ⟨a,b,c⟩ := arc h v.1.1.1
    have d := ih a v.2
    rw [List.length_cons,show ps.length+1=1+ps.length by omega,stepBy_add]
    refine ⟨d.1,?_⟩
    intro i l
    cases i with
    | zero =>
      rw [Tern.pin,zero,b,Nat.add_zero,← atLamp,zero,c]
      refine ⟨by simpa using v.1.1.2,?_⟩
      intro z
      have f := v.1.2
      rw [z] at f
      simpa using f
    | succ i =>
      have z := d.2 i (by omega)
      rw [place,Tern.pin,← compose,← atLamp,← compose,show k+1+i=k+(i+1) by omega] at z
      rw [Tern.pin,← atLamp,show i+1=1+i by omega]
      rw [show k+(1+i)=k+(i+1) by omega]
      exact z

theorem shiftFive (u : Data) (i : Nat) :
    watched (5+i)=watched i ∧ value u (5+i)=value u i := by
  simp only [watched,value,show (5+i)%5=i%5 by omega,and_self]

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic
