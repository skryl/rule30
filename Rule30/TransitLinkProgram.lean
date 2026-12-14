import Rule30.TransitLinkScan

/-!
Choose an initial control, an arbitrary finite input stream, and
arbitrary contents in the next unused part of the register after
that stream. The prescribed computation recurs at arbitrarily late
starting launches on a single finite-seed orbit. Equivalently, start
at such a launch with a finite patch on blank tails.
-/
namespace Rule30.Transit.Link
open Arithmetic (Tape Agree)
open Ruler (frame)

def total (d : Bool) (w : List Bool) := w.foldl (· ^^ ·) d

def compile (x : Row) (p : Nat) (r : Nat → Int) :
    Nat → Bool → List Bool → Nat → Nat
  | _, _, [], q => q
  | i, d, v::w, q =>
    prior (bias x p r i) d (compile x p r (i+1) (d ^^ v) w q)

variable {x : Row} {p i k : Nat} {r : Nat → Int} {a b : Int} {d : Bool} {w : List Bool}

theorem Level.compiled (h : Level x p r i) (lo : 5≤k)
    (last : source x p r (i+w.length) k=total d w) :
    let q := compile x p r i d w k
    k≤q ∧ source x p r i q=d ∧ visit x p r i q w.length=k ∧
      ∀ j, (l : j<w.length) → datum x p r i q j=w[j] := by
  induction w generalizing d i with
  | nil => exact ⟨Nat.le_refl _,last,rfl,fun j l => by simp at l⟩
  | cons v w ih =>
    let m := compile x p r (i+1) (d ^^ v) w k
    let q := prior (bias x p r i) d m
    have endbit : source x p r (i+1+w.length) k=total (d ^^ v) w := by
      rw [show i+1+w.length=i+(v::w).length by simp;omega]
      exact last
    obtain ⟨u,f,g,t⟩ := ih h.next endbit
    have low : 5≤m := Nat.le_trans lo u
    obtain ⟨_,e,l⟩ := prior.correct (bias x p r i) d m low
    have src : source x p r i q=d := (h.phase _).trans e
    have next : visit x p r i q 1=m := l
    have n : m≤q := by
      have v := (route.bounds (bias x p r i) q).2
      rw [show route (bias x p r i) q=m from l] at v
      omega
    rw [compile]
    refine ⟨Nat.le_trans u n,src,?_,?_⟩
    · rw [List.length_cons,Nat.add_comm w.length 1,visit.add,next]
      exact g
    intro j lt
    cases j with
    | zero =>
      have a := h.scan q 0
      have first : control x p r i q 0=d := (memory.zero ..).trans src
      have second : control x p r i q 1=(d ^^ v) := by
        rw [control,state,next,memory.zero]
        exact f
      rw [second,first] at a
      exact (show ∀ c y z : Bool, (c ^^ y)=(c ^^ z) → z=y by decide) _ _ _ a
    | succ j =>
      rw [List.getElem_cons_succ,datum,Nat.add_comm j 1,state.drop,next]
      exact t j (by simp at lt;omega)

/-- A prescribed finite computation can coexist with arbitrary
following register values at its final checkpoint. -/
theorem Level.program (h : Level x p r i) (start : Nat) (d : Bool) (w : List Bool)
    (n : Nat) (v : Tape) :
    ∃ q, start≤q ∧ control x p r i q 0=d ∧
      (∀ j, (l : j<w.length) → datum x p r i q j=w[j]) ∧
      Agree (n+1) (state x p r i q w.length) (push (total d w) v) := by
  let u := push (total d w) v
  obtain ⟨s,_,e⟩ := (h.more w.length).full 0 (n+1) u
  let k := s+2^(n+1)*(start+5)
  have hi : start+5≤k := by
    have m := Nat.mul_le_mul_right (start+5) (Nat.two_pow_pos (n+1))
    unfold k
    omega
  have eq : Agree (n+1) (memory x p r (i+w.length) 0 k) u := e _
  have endbit : source x p r (i+w.length) k=total d w :=
    (memory.zero ..).symm.trans (eq 0 (by omega))
  obtain ⟨lo,first,last,t⟩ := h.compiled (by omega) endbit
  refine ⟨compile x p r i d w k,by omega,(memory.zero ..).trans first,t,?_⟩
  rw [state,last]
  exact eq

/-- A launch shifted to time zero is a finite seed when the original
one is finite. The new evolution is ordinary Rule 30. -/
theorem launch.finite (e : Center.Edge x a) (stop : ∀ j>b, x j=false) (p i q : Nat) :
    let t := time p i q
    let y := launch x p i q
    (∀ j, j<a-2*t → y j=false) ∧ (∀ j, b<j → y j=false) ∧
      ∀ u, frame y u=frame x (t+u) := by
  refine ⟨fun j l => (e.after (time p i q)).2 (j+(time p i q:Int)) (by omega),?_,fun _ => (Ruler.add ..).symm⟩
  intro j l
  unfold launch frame
  have z : run (fun _ => false) (time p i q) (j+↑(time p i q))=false := by
    suffices h : ∀ (n : Nat) (j : Int), run (fun _ => false) n j=false from h _ _
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ _ ih => intro j;rw [run,step,ih,ih,ih];rfl
  rw [← z]
  exact light_cone (fun k lo _ => stop k (by omega))

end Rule30.Transit.Link
