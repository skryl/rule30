import Rule30.BobbinLogicReturnCyclerTwinStop

/-! At a variable population, count all matching cells of the
preceding suffix and following prefix. This count is independent
of the controller cut as long as that cut is aligned. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
open Action (act below rep)
open Reel (ticks)
set_option Elab.async false

def trail (active : Bool) (p : Digit) (w : Tape) := w.length-(core active p w).ones.length

def lead (active : Bool) (p : Digit) : Tape → Nat
  | [] => 0
  | i::w => if i=p+1 then lead active (onward active p) w+1 else 0

def start (active : Bool) (p : Digit) : Nat → Tape
  | 0 => []
  | n+1 => (p+1)::start active (onward active p) n

def span (active : Bool) (p : Digit) (w u : Tape) := trail active p w+lead active p u

variable {active : Bool} {p q : Digit} {w u a b x y : Tape} {n : Nat}

theorem lengthCore (active : Bool) (p : Digit) (w : Tape) :
    (core active p w).ones.length≤w.length := by
  obtain ⟨v,e,_⟩ := origin active p w
  have h := congrArg List.length e
  simp only [List.length_append,List.length_reverse] at h
  omega

theorem Gap.left (h : Gap active p w q) (a : Tape) :
    trail active q (a++w)=trail active p a+w.length := by
  have t := lengthCore active p a
  rw [trail,h.trim,trail,List.length_append]
  omega

theorem Gap.right (h : Gap active p w q) (a : Tape) :
    lead active p (w++a)=lead active q a+w.length := by
  induction h with
  | nil => simp
  | cons _ ih => rw [List.cons_append,lead,if_pos rfl,ih,List.length_cons,Nat.add_assoc]

theorem slide (h : Leads active p a q b) (e : a++x=b++y) :
    span active p a x=span active q b y := by
  obtain ⟨w,rfl,j⟩ := h
  rw [List.append_assoc] at e
  rw [List.append_cancel_left e,span,span,j.left,j.right]
  omega

theorem invariant (h : Aligned active p a q b) (e : a++x=b++y) :
    span active p a x=span active q b y :=
  h.elim (fun z => slide z e) (fun z => (slide z e.symm).symm)

theorem beginGap (active : Bool) (p : Digit) (n : Nat) :
    ∃q, Gap active p (start active p n) q := by
  induction n generalizing p with
  | zero => exact ⟨_,.nil _⟩
  | succ n ih =>
    obtain ⟨q,h⟩ := ih (onward active p)
    exact ⟨q,.cons h⟩

theorem beginLength (active : Bool) (p : Digit) (n : Nat) :
    (start active p n).length=n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [start,List.length_cons,ih]

theorem beginBound (e : n≤lead active p w) : ∃ v, w=start active p n++v := by
  induction n generalizing p w with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    cases w with
    | nil => rw [lead] at e;omega
    | cons i w =>
      rw [lead] at e
      split at e
      next h =>
        obtain ⟨v,g⟩ := ih (by exact Nat.le_of_succ_le_succ e)
        exact ⟨v,by rw [g,h,start,List.cons_append]⟩
      next => omega

theorem startZeros (k : Nat) : start false 4 k=ticks 0 k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (List.cons 0) ih

theorem tickLength (k : Nat) : (ticks 0 k).length=k := by
  rw [←startZeros,beginLength]

theorem zeroGap (k : Nat) : Gap false 4 (ticks 0 k) 4 := by
  induction k with
  | zero => exact .nil _
  | succ k ih => exact .cons ih

theorem countDeposit (k : Nat) (w u : Tape) :
    span false 4 w (ticks 0 k++u)=span false 4 w u+k := by
  rw [span,span,(zeroGap k).right,tickLength,Nat.add_assoc]

theorem zeroEnd (w : Tape) : ∃v, w=v++ticks 0 (trail false 4 w) := by
  obtain ⟨v,e,h⟩ := origin false 4 w
  obtain ⟨a,b⟩ := passive h
  rw [a] at b
  have l := congrArg List.length e
  simp only [List.length_append,List.length_reverse] at l
  have j : trail false 4 w=v.length := by unfold trail;omega
  exact ⟨_,by rw [j];exact e.trans (congrArg (List.append _) b)⟩

theorem zeroStart (w : Tape) : ∃v, w=ticks 0 (lead false 4 w)++v := by
  obtain ⟨v,e⟩ := beginBound (Nat.le_refl (lead false 4 w))
  exact ⟨v,by rw [←startZeros];exact e⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
