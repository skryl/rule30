import Rule30.DoubleTapeProbeSweep

/-! A local event test. Slot i uses the same single ray twice,
separated by half the tested period. The finite scanner state is
undecided, false or true. A zero pair continues the search. The
first other pair decides the test. No tape snapshot, table of tap
positions or stored counter value is consulted. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Sweep
set_option Elab.async false

def code (x y : Bool) : Option Bool :=
  if x then some false else if y then some true else none

def slot (z : Memory) (w k i : Nat) :=
  let n := radix w*(i+1)
  code ((advance z n).cells (ray i)) ((advance z (n+radix k)).cells (ray i))

def scan (z : Memory) (w k : Nat) : Nat → Option Bool
  | 0 => none
  | u+1 =>
    match scan z w k u with
    | some b => some b
    | none => slot z w k u

def probe (z : Memory) (w : Nat) : Nat → Bool
  | 0 => low z == 0
  | k+1 => (low z == 0) && (scan z w k (256*radix w)).getD false

variable {z : Memory} {k w i u : Nat}

theorem slot.same (h : Valid z) (m : k<w) (l : i<depth z k) :
    slot z w k i=if z.cells (ray i) then some false else none := by
  have q := right h w (i+1) (ray i) (deep h m (Nat.le_of_lt l))
  have p := ((h.after (radix w*(i+1))).change k).2 (ray i)
    (by rw [h.stable];unfold tap ray;omega)
  dsimp only [slot]
  rw [advance.add,p,q,code]
  cases z.cells (ray i) <;> rfl

theorem slot.last (h : Valid z) (m : k<w) (l : i=depth z k) :
    slot z w k i=some (!z.cells (ray i)) := by
  have q := right h w (i+1) (ray i) (deep h m (Nat.le_of_eq l))
  have p := h.flip (radix w*(i+1)) k
  rw [tap,←l] at p
  dsimp only [slot]
  rw [p,q]
  cases z.cells (ray i) <;> rfl

theorem scan.before (h : Valid z) (m : k<w) (l : u≤depth z k) :
    (scan z w k u=none ↔ ∀ i<u, z.cells (ray i)=false) ∧ scan z w k u≠some true := by
  induction u with
  | zero => simp [scan]
  | succ u ih =>
    obtain ⟨g,e⟩ := ih (by omega)
    rw [scan,slot.same h m (by omega)]
    cases q : scan z w k u with
    | none =>
      have b := g.mp q
      cases a : z.cells (ray u)
      · refine ⟨⟨fun _ i v => ?_,fun _ => rfl⟩,by decide⟩
        by_cases t : i=u
        · rw [t,a]
        exact b _ (by omega)
      exact ⟨⟨by intro f;contradiction,fun f => by
        have := f u (by omega);rw [a] at this;contradiction⟩,by decide⟩
    | some b =>
      have bad : ¬∀ i<u+1, z.cells (ray i)=false :=
        fun f => by have := g.mpr (fun i r => f i (by omega));rw [q] at this;contradiction
      refine ⟨⟨by intro f;contradiction,fun f => False.elim (bad f)⟩,?_⟩
      exact fun v => e (q.trans v)

theorem scan.keep {b : Bool} (e : scan z w k u=some b) (l : u≤i) :
    scan z w k i=some b := by
  induction i with
  | zero => rwa [Nat.eq_zero_of_le_zero l] at e
  | succ i ih =>
    by_cases q : u=i+1
    · rwa [q] at e
    rw [scan,ih (by omega)]

theorem scan.correct (a : Origin z) (m : k<w) :
    (scan z w k (256*radix w)).getD false=true ↔
      ∀ i≤depth z k, z.cells (ray i)=false := by
  let d := depth z k
  obtain ⟨g,e⟩ := scan.before a.valid m (Nat.le_refl d)
  have l : d+1≤256*radix w := depth.bound a m
  cases q : scan z w k d with
  | none =>
    have t : scan z w k (d+1)=some (!z.cells (ray d)) := by
      rw [scan,q]
      exact slot.last a.valid m rfl
    rw [scan.keep t l]
    change (!z.cells (ray d))=true ↔ ∀ i≤d, z.cells (ray i)=false
    rw [Bool.not_eq_true']
    refine ⟨fun r i v => ?_,fun f => f _ (Nat.le_refl _)⟩
    by_cases y : i=d
    · rw [y,r]
    exact g.mp q _ (by omega)
  | some b =>
    have v : b=false := by cases b; rfl;exact False.elim (e q)
    rw [v] at q
    rw [scan.keep q (Nat.le_of_lt l)]
    exact ⟨by intro f;contradiction,fun f => by
      have := g.mpr (fun i r => f i (Nat.le_of_lt r));rw [q] at this;contradiction⟩

theorem probe.correct (a : Origin z) (l : k≤w) :
    probe z w k=test z k := by
  cases k with
  | zero => rfl
  | succ k =>
    apply Bool.eq_iff_iff.mpr
    rw [probe,Bool.and_eq_true,beq_iff_eq,scan.correct a l,blank a]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo.Sweep
