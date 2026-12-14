import Rule30.RayListenBank

/-!
A uniform decoder for *all* words of a carry register. Only one raw
cell of the receiver is observed. The decoder looks up a phase of
the known reference source. This lookup is external to Rule 30.
-/
namespace Rule30.Listen
open Arithmetic (Tape Agree)
open Ruler (frame)
open Transit.Front (Rays)

variable {x : Row} {j : Int} {p i k n : Nat} {r : Nat → Int}

theorem Clock.later (h : Clock x j p) (t : Nat) : Clock (frame x t) j p :=
  ⟨by rw [← Ruler.add]; exact h.shift t,h.even⟩

theorem uniquePhase (h : Rays x 1 r) (lo : i<2^(n+2)) (hi : k<2^(n+2))
    (s : Same (2^(n+1)) (record (frame x i) (r (n+1))) (record (frame x k) (r (n+1)))) :
    i=k := by
  have a := listening h n
  have b := (same_iff (a.later i) (a.later k)).1 s
  apply Decidable.byContradiction
  intro ne
  obtain ⟨t,_,diff⟩ := Transit.West.distinct (Transit.Sense.level h (n+1)) lo hi ne
  exact diff (congrArg Transit.West.visible (b t))

/-- Linear lookup in the table of changes of a single reference ray. -/
def accepts (x : Row) (j : Int) (p : Nat) (w : Film) (k : Nat) : Bool :=
  (List.range (2*p)).all fun t => change (record (frame x k) j) t == change w t

def lookup (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => if f k then k else lookup f k

def phase (x : Row) (r : Nat → Int) (n : Nat) (w : Film) :=
  lookup (accepts x (r (n+1)) (2^(n+1)) w) (2^(n+2))

theorem accepts_iff (w : Film) :
    accepts x j p w k=true ↔ Same p (record (frame x k) j) w := by
  simp [accepts,Same,List.all_eq_true]

theorem found {f : Nat → Bool} (a : i<k) (ok : f i=true)
    (unique : ∀ b<k, f b=true → b=i) : lookup f k=i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [lookup]
    split
    next e => exact unique _ (by omega) e
    next e =>
      have ne : i≠k := by rintro rfl; exact e ok
      exact ih (by omega) (fun b lt => unique b (by omega))

theorem phaseOf (h : Rays x 1 r) (lo : i<2^(n+2)) {w : Film}
    (e : Same (2^(n+1)) (record (frame x i) (r (n+1))) w) :
    phase x r n w=i := by
  apply found lo ((accepts_iff w).2 e)
  intro b lt f
  apply uniquePhase h lt lo
  exact fun t l => ((accepts_iff w).1 f t l).trans (e t l).symm

def recover (x : Row) (r : Nat → Int) (n : Nat) (w : Film) : Tape :=
  fun k => frame x (phase x r n w) (r k)

/-- The same arbitrary initial receiver v works for every word.
Only its record at −1 through tick 2^(n+2) enters the decoder. -/
theorem readsWord (h : Rays x 1 r) (v : Row) (n : Nat) (a : Tape) :
    let i := Transit.Front.find x 1 r 0 0 a (n+2)
    let y := load v (frame x i) (r (n+1))
    let w := record y 0
    i<2^(n+2) ∧ phase x r n w=i ∧ Agree (n+2) (recover x r n w) a ∧
      ∀ k<n+2, y (r k-r (n+1))=a k := by
  let i := Transit.Front.find x 1 r 0 0 a (n+2)
  have f := h.finds 0 0 (n+2) a
  have raw (k : Nat) (l : k<n+2) : frame x i (r k)=a k := by
    simpa only [Transit.Front.sample,Nat.zero_add,Nat.pow_zero,Nat.one_mul,i] using f.2 k l
  have q := phaseOf h f.1 (w:=record (load v (frame x i) (r (n+1))) 0)
    (fun t _ => (congrFun (changes v (frame x i) (r (n+1))) t).symm)
  refine ⟨f.1,q,?_,?_⟩
  · intro k l
    unfold recover
    rw [q]
    exact raw k l
  intro k l
  have le : r (n+1) ≤ r k := by
    by_cases u : k=n+1
    · simp [u]
    exact Int.le_of_lt (h.earlier (by omega))
  simpa only [Ruler.origin]
    using (installed v (frame x i) (r (n+1)) 0 (r k-r (n+1)) (by omega)).trans
      (by rw [Ruler.origin,show r (n+1)+(r k-r (n+1))=r k by omega];exact raw k l)

/-- Read the register on the original orbit, at any tick. No reset,
change of receiver or change to the seed is required. -/
theorem readsAt (h : Rays x 1 r) (n t : Nat) :
    let w := record (frame x t) (r (n+1))
    phase x r n w=t%2^(n+2) ∧
    ∀ k<n+2, recover x r n w k=frame x t (r k) := by
  let d := 2^(n+2)
  let i := t%d
  let j := r (n+1)
  have per (v : Nat) (a : Int) (l : j≤a) :
      frame (frame x i) v a=frame (frame x t) v a := by
    have f := Transit.West.repeats (Transit.Sense.level h (n+1)) (i+v) (t/d) a l
    rw [← Ruler.add,← Ruler.add]
    rw [← Ruler.add,show i+v+2^(n+1+1)*(t/d)=t+v by
      rw [show i+v+2^(n+1+1)*(t/d)=i+d*(t/d)+v from Nat.add_right_comm i v (d*(t/d))]
      rw [show i+d*(t/d)=t by exact Nat.mod_add_div t d]] at f
    exact f.symm
  have q := phaseOf h (i:=i) (n:=n) (Nat.mod_lt t (Nat.two_pow_pos _))
    (w:=record (frame x t) j)
    (fun s _ => by rw [action,action,per _ _ (Int.le_refl _),per _ _ (by omega)])
  refine ⟨q,fun k l => ?_⟩
  unfold recover
  rw [q]
  have a : j≤r k := by
    by_cases e : k=n+1
    · simp [j,e]
    exact Int.le_of_lt (h.earlier (by omega))
  simpa only [Ruler.origin] using per 0 (r k) a

end Rule30.Listen
