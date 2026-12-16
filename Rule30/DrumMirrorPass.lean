import Rule30.DrumMirrorRail

/-! Check a delay or a release with explicit eastern independence
bounds. A later turn may recover width lost on an earlier turn. -/
namespace Rule30.DrumMirror.Rail
open Packet Plan.Packed Stride
open Recurrent (frame frame_add frame_zero)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxHeartbeats 3000000

abbrev Bounds := List (Nat × String)

def check (m u : Nat) : List Nat → Bounds → Nat → Nat → Bool
  | [],[],n,a => decide (m≤n) && agree m a u
  | q::qs,(r,s)::ps,n,a =>
    let z := join 1 19 q a
    let v := evolve z 13
    let d := Stride.parse s
    (elapsed d == 13) && checkSteps v r (19+n) z d && check m u qs ps r v
  | _,_,_,_ => false

variable {m u n a : Nat} {x : Row} {qs ys : List Nat} {ps : Bounds}

theorem Held.pass (h : Held x (qs++ys) n a) (safeQ : qs.all safe=true)
    (ok : check m u qs ps n a=true) : Held (frame x qs.length) ys m u := by
  induction qs generalizing x ps n a with
  | nil =>
    cases ps with
    | nil =>
      rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
      rw [List.length_nil,frame_zero]
      exact ⟨h.tape,h.data.replace ok.1 ok.2⟩
    | cons => contradiction
  | cons q qs ih =>
    cases ps with
    | nil => contradiction
    | cons rs ps =>
      rcases rs with ⟨r,s⟩
      rw [List.all_cons,Bool.and_eq_true] at safeQ
      rw [List.cons_append] at h
      rw [check,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨p,tape⟩ := h.tape.next safeQ.1
      have g := sound (p.append h.data) ok.1.2
      rw [ok.1.1] at g
      have d : Has (frame x 1) 0 r (evolve (join 1 19 q a) 13) := by
        intro i l
        rw [g _ l,frame]
        congr 1
        omega
      rw [List.length_cons,show qs.length+1=1+qs.length by omega,frame_add]
      exact ih ⟨tape,d⟩ safeQ.2 ok.2

def copies (qs : List Nat) : Nat → List Nat
  | 0 => []
  | k+1 => qs++copies qs k

theorem Held.loop (h : Held x (copies qs n++ys) m u) (safeQ : qs.all safe=true)
    (ok : check m u qs ps m u=true) :
    Held (frame x (qs.length*n)) ys m u := by
  induction n generalizing x with
  | zero => rw [Nat.mul_zero,frame_zero];exact h
  | succ n ih =>
    rw [copies,List.append_assoc] at h
    rw [Nat.mul_succ,Nat.add_comm,frame_add]
    exact ih (h.pass safeQ ok)

theorem Held.see (h : Held x (qs++ys) n a) (safeQ : qs.all safe=true)
    (ok : check 7 u qs ps n a=true) : frame x qs.length 6=u.testBit 6 :=
  ((h.pass safeQ ok).data 6 (by decide)).symm

end Rule30.DrumMirror.Rail
