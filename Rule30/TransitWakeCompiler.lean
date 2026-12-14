import Rule30.TransitWakeLoad
import Rule30.TransitWestGates

/-!
Compile a finite sequence of pulses with an arbitrary terminal
left half-line. The cut is absolute, so restoring the period-28
left tail needs no change of phase convention across different
target addresses.
-/
namespace Rule30.Transit.Wake
open Carrier (ray Agree)
open Commands (Op Tail)
open West (previous previous_pair correct shift shift_ray)
open West.Gates (Loaded applyOps)

def compile (c : Int) (u : List Op) (y : Row) :=
  u.foldr (fun q z => previous z (c-1) q) y

variable {x y : Row} {j c : Int} {n t r : Nat} {q : Op} {u : List Op}

theorem compile.join (c : Int) (u v : List Op) (y : Row) :
    compile c (u++v) y=compile c u (compile c v y) :=
  List.foldr_append

theorem compile.first (h : Agree c x (compile c (q::u) y)) :
    (x (c-1),x c)=q ∧ Agree c (ray x 1) (compile c u y) := by
  have p := previous_pair (compile c u y) (c-1) q
  rw [Int.sub_add_cancel] at p
  refine ⟨by rw [h _ (by omega),h _ (by omega)];exact p,fun j l => ?_⟩
  exact (h.after 1 j l).trans (correct _ _ _ _ (by omega))

theorem compile.gates (h : Agree c x (compile c u y)) (a : Loaded (shift x c) r) :
    Agree c (ray x u.length) y ∧ Loaded (shift (ray x u.length) c) (applyOps r u) := by
  induction u generalizing x r with
  | nil => rw [List.length_nil,start];exact ⟨h,a⟩
  | cons q u ih =>
    obtain ⟨p,g⟩ := compile.first h
    have e : Commands.pair (shift x c) 0=q := by
      simpa [Commands.pair,shift,show (-1:Int)+c=c-1 by omega] using p
    have b := a.next e
    rw [shift_ray] at b
    rw [List.length_cons,Nat.add_comm _ 1,Carrier.add]
    exact ih g b

theorem compile.left (room : 0≤c) (u : List Op) (h : Tail y n (t+u.length)) :
    Tail (compile c u y) (n+u.length) t := by
  induction u generalizing t with
  | nil => exact h
  | cons q u ih =>
    rw [List.length_cons,show n+(u.length+1)=n+u.length+1 by omega]
    rw [List.length_cons,show t+(u.length+1)=t+1+u.length by omega] at h
    have b := ih h
    apply Commands.restore
    intro k l
    exact (correct (compile c u y) (c-1) q _ (by omega)).trans (b _ l)

/-- Seven such ticks connect the cleared 14-cell workspace to an
arbitrary eventual left register without changing the accumulator. -/
def fill (j : Int) (n : Nat) (y : Row) :=
  compile (j-1) (List.replicate n (false,false)) y

theorem fill.release (h : Agree (j-1) x (fill j n y)) :
    Agree (j-1) (ray x n) y ∧ ray x n j=x j := by
  induction n generalizing x with
  | zero => rw [start];exact ⟨h,rfl⟩
  | succ n ih =>
    rw [fill,List.replicate_succ] at h
    obtain ⟨p,g⟩ := compile.first h
    obtain ⟨a,b⟩ := ih g
    rw [Nat.add_comm,Carrier.add,b]
    rw [show j-1-1=j-2 by omega,Prod.mk.injEq] at p
    exact ⟨a,by rw [show 1=0+1 by rfl,Carrier.advance,start,p.1,p.2];simp [localRule]⟩

theorem fill.zero (j : Int) (n : Nat) (y : Row) (k : Int)
    (lo : j-2*n≤k) (hi : k<j) : fill j n y k=false := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    let z := fill j (n+1) y
    have e : Agree (j-1) z (compile (j-1) ((false,false)::
        List.replicate n (false,false)) y) := by
      unfold z fill
      rw [List.replicate_succ];exact fun _ _ => rfl
    obtain ⟨p,g⟩ := compile.first e
    rw [show j-1-1=j-2 by omega,Prod.mk.injEq] at p
    suffices ∀ d : Nat, ∀ i : Int, j-2*↑(n+1:Nat)≤i → j-(d:Int)≤i → i<j → z i=false from
      this (j-k).toNat k lo (by omega) hi
    intro d
    induction d with
    | zero => intro i h l r;omega
    | succ d hd =>
      intro i low lt top
      by_cases a : i=j-1
      · rw [a];exact p.2
      by_cases b : i=j-2
      · rw [b];exact p.1
      have q : ray z 1 (i+2)=false :=
        (g _ (by omega)).trans (ih _ (by omega) (by omega))
      rw [show 1=0+1 by rfl,Carrier.advance,start,Int.add_sub_cancel,
        hd (i+2-1) (by omega) (by omega) (by omega),
        hd (i+2) (by omega) (by omega) (by omega)] at q
      simpa [localRule] using q

end Rule30.Transit.Wake
