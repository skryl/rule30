import Rule30.ForwardLoomRace
import Rule30.ForwardLoomLift

/-!
Independent halves of a constant-width patch for each capacity.
The half-widths, absolute start and both tails agree for the whole
square 0 ≤ n,m ≤ N. Counter subtraction exactly tracks simultaneous
lowering of both levels of the three-rule source.
-/
namespace Rule30.ForwardLoom.Shutter
open Quick.Seven.Library.Steer (base wall)
open Rotor.Front.Pair.Compass

def span (N : Nat) := 31+42*closeAt N

def machine (N : Nat) : Encoding where
  left := ⟨List.ofFn (fun i : Fin 137 => base (-1-↑i.val)),by rw [List.length_ofFn];decide⟩
  right := ⟨[false],by decide⟩
  start _ := -↑(span N)
  data w := w

def low (N m : Nat) :=
  List.ofFn (fun i : Fin (span N+1) => west (closeAt m) (-↑(span N)+↑i.val))

def high (N n : Nat) :=
  List.ofFn (fun i : Fin (arrive N) => decide (i.val+1=arrive n))

def patch (N n m : Nat) := low N m ++ high N n

def layout (N n m : Nat) := (machine N).row (patch N n m)

theorem widths (N n m : Nat) :
    (low N m).length=span N+1 ∧ (high N n).length=arrive N := by
  simp only [low,high,List.length_ofFn,and_self]

variable {N n m : Nat}

theorem lowerCell (b : m≤N) (n : Nat) (i : Int) (hi : i≤0) :
    layout N n m i=west (closeAt m) i := by
  rw [layout,Encoding.row]
  by_cases l : i< -↑(span N)
  · rw [if_pos (show i<(machine N).start (patch N n m) from l),
      exterior _ i (by dsimp [span,closeAt] at *;omega)]
    simp only [machine,Period.read,List.length_ofFn,List.get_eq_getElem,
      List.getElem_ofFn,wall,base]
    dsimp [span,closeAt] at *
    congr 2
    omega
  rw [if_neg (show ¬i<(machine N).start (patch N n m) from l)]
  simp only [machine,patch,List.length_append,(widths N n m).1,(widths N n m).2,
    List.get_eq_getElem]
  rw [dif_pos (by omega),List.getElem_append_left (by rw [(widths N n m).1];omega)]
  simp only [low,List.getElem_ofFn]
  congr 1
  omega

theorem upperCell (N n m : Nat) (i : Int) (lo : 0<i) (hi : i≤arrive N) :
    layout N n m i=decide (i=↑(arrive n)) := by
  rw [layout,Encoding.row,if_neg (show ¬i<(machine N).start (patch N n m) by
    change ¬i< -↑(span N);omega)]
  simp only [machine,patch,List.length_append,(widths N n m).1,(widths N n m).2,
    List.get_eq_getElem]
  rw [dif_pos (by omega),List.getElem_append_right (by rw [(widths N n m).1];omega)]
  simp only [high,List.getElem_ofFn,(widths N n m).1]
  apply decide_eq_decide.mpr
  omega

theorem installed (a : n≤N) (b : m≤N) : Counters (layout N n m) n m := by
  constructor
  · intro i hi
    by_cases lo : i≤0
    · exact lowerCell b n i lo
    rw [upperCell N n m i (by omega) (by dsimp [arrive] at *;omega),
      decide_eq_false (by omega),gap _ _ (by omega)]
  rw [upperCell N n m _ (by dsimp [arrive];omega) (by dsimp [arrive];omega),
    decide_eq_true rfl]

theorem exact_halt (a : n≤N) (b : m≤N) :
    detector.eventually (layout N n m) ↔ Trim.fires (Source.tape n m) := by
  rw [(installed a b).exact,Source.exact]

theorem first_mark (a : n≤N) (b : m≤N) (e : n<m) :
    Trim.event (Source.tape n m) (n+1) ∧
    (∀ i≤n, ¬Trim.event (Source.tape n m) i) ∧
    First (layout N n m) (137*(n+1)+64) :=
  ⟨(Source.first e).1,(Source.first e).2,(installed a b).first e⟩

theorem physical (a : n≤N) (b : m≤N) (k : Nat) (h : k≤n) (g : k≤m) :
    iterateSource (Triad.step Trim.exampleCode) (Source.state n m) k=
      Source.state (n-k) (m-k) ∧
    Counters (run (layout N n m) (137*k)) (n-k) (m-k) ∧
    ∀ s<137*k, ¬detector.fires (run (layout N n m) s) := by
  refine ⟨?_,(installed a b).sub _ h g⟩
  clear a b
  induction k generalizing n m with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rw [iterateSource,Source.descend,ih (by omega) (by omega),
          Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub]

theorem states {S : Type} (N : Nat) (start : S) (read : S → Bool → S) (done : S → Bool)
    (good : ∀ n≤N, ∀ m≤N, done ((patch N n m).foldl read start)=true ↔
      detector.eventually (layout N n m)) :
    ∀ i≤N, ∀ j≤N,
      (low N i).foldl read start=(low N j).foldl read start → i=j := by
  have apart (i j : Nat) (e : i<j) (b : j≤N)
      (same : (low N i).foldl read start=(low N j).foldl read start) : False := by
    have a : i≤N := by omega
    have x := (good i a j b).mpr ((installed a b).exact.mpr e)
    rw [patch,List.foldl_append,←same,←List.foldl_append] at x
    exact Nat.lt_irrefl _ ((installed a a).exact.mp ((good i a i a).mp x))
  intro i a j b same
  rcases Nat.lt_trichotomy i j with e|e|e
  · exact False.elim (apart i j e b same)
  · exact e
  exact False.elim (apart j i e a same.symm)

theorem nonregular (N : Nat) (start : Fin N) (read : Fin N → Bool → Fin N)
    (done : Fin N → Bool)
    (good : ∀ n≤N, ∀ m≤N, done ((patch N n m).foldl read start)=true ↔
      detector.eventually (layout N n m)) : False := by
  let f := fun i => (low N i).foldl read start
  have q := Triad.numbers (fun i => (f i).val) (N+1) N (fun i _ => (f i).isLt)
    (fun i j a b h => states N start read done good i (by omega) j (by omega) (Fin.ext h))
  omega

end Rule30.ForwardLoom.Shutter
