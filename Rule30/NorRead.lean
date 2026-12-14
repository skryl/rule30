import Rule30.NorRecurrence

/-!
Physical continuations on a family of NOR sweeps. The selected
address and times do not depend on diagnostic edits. Each return
preserves the input bits, all the setup cells for the specified
continuation, and the right context needed for further returns.
-/
namespace Rule30.NorSweep
open Counter Pulse BlockReturn Writeback

variable {x y : Row} {j : Int} {c a : Bool} {t u d n k : Nat}

/-- A diagnostic change of the two gate inputs. -/
def putBoth (x : Row) (j : Int) (c a : Bool) : Row :=
  put (put x j c) (j+1) a

/-- The two inputs are free. The rest of the designated block and
the entire right exterior are taken from the unmodified pass. -/
structure Prepared (x : Row) (j : Int) (d t : Nat) (c a : Bool) : Prop where
  right : Above (j+2) x (cell one t)
  prior : ∀ i, left j d ≤ i → i < j → x i = cell one t i
  first : x j = c
  second : x (j+1) = a

theorem prepared (j : Int) (d t : Nat) (c a : Bool) :
    Prepared (putBoth (cell one t) j c a) j d t c a := by
  constructor
  · intro i hi; rw [putBoth,put,if_neg (by omega),put,if_neg (by omega)]
  · intro i lo hi; rw [putBoth,put,if_neg (by omega),put,if_neg (by omega)]
  · rw [putBoth,put,if_neg (by omega),put,if_pos rfl]
  rw [putBoth,put,if_pos rfl]

theorem Prepared.edit (h : Prepared x j d t c a) (b z : Bool) :
    Prepared (putBoth x j b z) j d t b z := by
  constructor
  · intro i hi; rw [putBoth,put,if_neg (by omega),put,if_neg (by omega),h.right i hi]
  · intro i lo hi; rw [putBoth,put,if_neg (by omega),put,if_neg (by omega),h.prior i lo hi]
  · rw [putBoth,put,if_neg (by omega),put,if_pos rfl]
  rw [putBoth,put,if_pos rfl]

theorem Prepared.recur (h : Prepared x j d t c a)
    (rt : Returned one (left j d) (width d) t u) :
    Prepared (cell x (u-t)) j d u c a := by
  have right : Above (left j d + ↑(width d)) x (cell one t) := by
    rw [width_end];exact h.right
  have to_ : ∀ i, left j d ≤ i → i < j+2 → cell x (u-t) i = x i := by
    intro i lo hi
    exact rt.same x right i lo (by rw [width_end];exact hi)
  constructor
  · have p := rt.right right
    rwa [width_end] at p
  · intro i lo hi
    have e := rt.same (cell one t) (fun _ _ => rfl) i lo (by rw [width_end];omega)
    rw [← step_rows,Nat.add_sub_of_le rt.order] at e
    rw [to_ _ lo (by omega),h.prior i lo hi,e]
  · rw [to_ _ (by unfold left;omega) (by omega),h.first]
  rw [to_ _ (by unfold left;omega) (by omega),h.second]

def fold (p : Nat → Bool) (a : Bool) : Nat → Bool
  | 0 => a
  | n+1 => nor (p n) (fold p a n)

def input (i s : Nat) (c : Bool) (r : Nat) :=
  if r = 0 then c else command i (s+r)

private theorem within (h : Prepared x j d t c a)
    (k : Nat) (i : Int) (lo : left j d ≤ i) (hi : i+2*(k:Int) < j) :
    cell x k i = cell (cell one t) k i :=
  light_cone (fun q l u => h.prior q (by omega) (by omega))

variable {f : Family} {s i : Nat}

/-- At the later visit the stored pair is consumed again. Every following
command through depth d is the actual command of that sweep. -/
theorem Prepared.execute
    (h : Prepared x (f.site s) d (f.time i s) c a) (hs : warm (f.index i) ≤ s)
    (k : Nat) (hk : k ≤ d) :
    Gate (cell x k) (f.site s-2*k) (input (f.index i) s c k)
      (fold (input (f.index i) s c) a k) := by
  have ordinary (r : Nat) :
      Gate (cell (cell one (f.time i s)) r) (f.site s-2*r)
        (command (f.index i) (s+r)) (value (f.index i) (s+r)) := by
    have ref := f.here (i:=i) (s:=s+r) (by omega)
    rwa [show f.time i (s+r) = f.time i s + r by unfold Family.time visit;omega,
      show f.site (s+r) = f.site s-2*r by unfold Family.site address;omega,step_rows] at ref
  have mark (r : Nat) (hr : r ≤ d) : cell x r (f.site s-2*r-1) = true := by
    rw [within h _ _ (by unfold left;omega) (by omega),(ordinary r).high]
  induction k with
  | zero =>
    simp only [Int.ofNat_zero,Int.mul_zero,Int.sub_zero,input,if_pos,fold]
    exact ⟨(Pulse.start _ _).trans (by
      rw [h.prior _ (by unfold left;omega) (by omega),(f.here hs).high]),
      (Pulse.start _ _).trans h.first,(Pulse.start _ _).trans h.second⟩
  | succ k ih =>
    have prev := ih (by omega)
    refine ⟨mark _ hk,?_,?_⟩
    · rw [input,if_neg (by omega)]
      apply Eq.trans _ (ordinary (k+1)).op
      rw [tick,tick (cell one (f.time i s)),
        show f.site s-2*↑(k+1:Nat)+1 = f.site s-2*k-1 by omega,
        prev.high,(ordinary k).high,within h _ _ (by unfold left;omega) (by omega)]
      simp
    rw [show f.site s-2*↑(k+1:Nat)+1 = f.site s-2*k-1 by omega,
      step_rows,prev.result,fold]

namespace Schedule

variable (q : Schedule f d n)

def aIndex (k : Nat) := 2*q.pick k
def bIndex (k : Nat) := 2*q.pick k+1
def early (k : Nat) := f.time (q.aIndex k) q.offset
def late (k : Nat) := f.time (q.bIndex k) q.offset
def loc := f.site q.offset

theorem order_pair (k : Nat) : q.early k < q.late k :=
  f.later (show q.aIndex k < q.bIndex k by unfold aIndex bIndex;omega) _

theorem order_next {k l : Nat} (h : k < l) (hl : l ≤ n) : q.late k < q.early l :=
  f.later (show q.bIndex k < q.aIndex l by
    have := q.order h hl
    unfold aIndex bIndex
    omega) _

theorem active (k : Nat) (hk : k ≤ n) :
    warm (f.index (q.aIndex k)) ≤ q.offset :=
  Nat.le_trans (warm_mono (Nat.le_of_lt (f.order (Nat.lt_succ_self _)))) (q.on _ hk)

theorem first_gate (k : Nat) (hk : k ≤ n) :
    Gate (cell one (q.early k)) q.loc false false := by
  have a := f.here (q.active k hk)
  have h := q.pair k hk
  unfold aIndex at a
  rw [h.1,h.2.1] at a
  exact a

theorem second_gate (k : Nat) (hk : k ≤ n) :
    Gate (cell one (q.late k)) q.loc true (value (f.index (q.bIndex k)) q.offset) := by
  have a := f.here (i:=q.bIndex k) (q.on _ hk)
  unfold bIndex at a
  rw [(q.pair k hk).2.2] at a
  exact a

/-- On one ordinary run a 0 and a 1 are supplied alternately at the
same right-moving command address. The raw outputs alternate as well. -/
theorem alternates (k : Nat) (hk : k ≤ n) :
    cell one (q.early k) q.loc = false ∧ cell one (q.early k+1) (q.loc-1) = true ∧
    cell one (q.late k) q.loc = true ∧ cell one (q.late k+1) (q.loc-1) = false := by
  have a := q.first_gate k hk
  have b := q.second_gate k hk
  rw [step_rows,step_rows one (q.late k),a.result,b.result]
  exact ⟨a.op,rfl,b.op,rfl⟩

theorem return_early {k l : Nat} (h : k ≤ l) (hl : l ≤ n) :
    Returned one (left q.loc d) (width d) (q.early k) (q.early l) :=
  q.revisit 0 (by decide) k l h hl

theorem return_late {k l : Nat} (h : k ≤ l) (hl : l ≤ n) :
    Returned one (left q.loc d) (width d) (q.late k) (q.late l) :=
  q.revisit 1 (by decide) k l h hl

/-- At an early phase change either or both of its zero inputs.
The same values are read and used at every later early phase. The
returned state is itself suitable for another independent change. -/
theorem two_edits {k l : Nat} (h : k ≤ l) (hl : l ≤ n) (b z : Bool) :
    let y := putBoth (cell one (q.early k)) q.loc b z
    let Δ := q.early l-q.early k
    Prepared (cell y Δ) q.loc d (q.early l) b z ∧
    cell y (Δ+1) (q.loc-1) = nor b z ∧
    ∀ r ≤ d, Gate (cell y (Δ+r)) (q.loc-2*r)
      (input (f.index (q.aIndex l)) q.offset b r)
      (fold (input (f.index (q.aIndex l)) q.offset b) z r) := by
  intro y Δ
  have p : Prepared (cell y Δ) q.loc d (q.early l) b z :=
    (prepared _ _ _ _ _).recur (q.return_early h hl)
  refine ⟨p,?_,?_⟩
  · have g : Gate (cell y Δ) q.loc b z :=
      ⟨(p.prior _ (by unfold left;omega) (by omega)).trans (q.first_gate _ hl).high,
        p.first,p.second⟩
    rw [step_rows,g.result]
  intro r hr
  rw [step_rows]
  exact Prepared.execute (f:=f) (i:=q.aIndex l) (s:=q.offset) p (q.active l hl) _ hr

end Schedule
end Rule30.NorSweep
