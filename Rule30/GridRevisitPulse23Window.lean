import Rule30.GridRevisitPulse23Run

/-!
Finite profile language for a counter restart. Each ray consumes one raw bit. Its unknown future is represented by a set of possible five-trit suffixes. New trits range over every continuation allowed by the existing three-trit law.
-/
namespace Rule30.Grid.Revisit.Pulse23
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Restart

def tritOf (k : Nat) : Carry :=
  if k%3=0 then cold else if k%3=1 then warm else hot

def unpack : Nat → Nat → Trace
  | 0,_ => []
  | d+1,k => tritOf k :: unpack d (k/3)

abbrev Family := List Trace

def Held (x : Tape) (n : Nat) (p : Trace) (u : Family) : Prop :=
  ∃s ∈ u,At x n (p++s)

def atEnd : Trace → Bool → Bool
  | [],b => b
  | q::p,b => atEnd p (q.next b).bit

theorem parts (p s : Trace) (b : Bool) :
    cross (p++s) b=cross p b ++ cross s (atEnd p b) := by
  induction p generalizing b with
  | nil => rfl
  | cons a p ih => rw [List.cons_append,cross,cross,atEnd,ih,List.cons_append]

def check (g : Trace) (v : Family) : Nat → Trace → Bool
  | 0,s => v.any fun r => s == g++r
  | d+1,s => [cold,warm,hot].all fun q => !lawful (s++[q]) || check g v d (s++[q])

variable {x : Tape} {n d : Nat} {s p g : Trace} {u v : Family} {b : Bool}

theorem continueWith (h : At x n s) (c : check g v d s=true) :
    Held x n g v := by
  induction d generalizing s with
  | zero =>
    obtain ⟨t,l,e⟩ := List.any_eq_true.mp c
    exact ⟨t,l,by rwa [←beq_iff_eq.mp e]⟩
  | succ d ih =>
    obtain ⟨q,a⟩ := h.more
    have f := valid x n (s++[q]).length
    rw [show trace x n _=_ from a] at f
    have r := List.all_eq_true.mp c q (by cases q <;> simp)
    rw [f,Bool.not_true,Bool.false_or] at r
    exact ih a r

def accepts (u : Family) (e : Bool) (g : Trace) (v : Family) : Bool :=
  u.all fun r => check g v g.length (cross r e)

theorem ray (h : Held x n p u) (w : x n=b)
    (a : accepts u (atEnd p b) g v=true) :
    Held x (n+1) (cross p b++g) v := by
  obtain ⟨s,l,f⟩ := h
  have t : At x (n+1) (cross p b ++ cross s (atEnd p b)) := by
    rw [←parts]
    have r := (one x n (p++s).length).trans (by rw [w, show trace x n _=_ from f])
    unfold At
    rw [(congrArg List.length r).symm,size]
    exact r
  obtain ⟨a0,a1⟩ := t.take
  obtain ⟨r,e,u⟩ := continueWith a1 (List.all_eq_true.mp a s l)
  exact ⟨r,e,by rw [List.append_assoc];exact a0.extend u⟩

end Restart

end Rule30.Grid.Revisit.Pulse23
