import Rule30.QuickLibrarySteer

/-! The eastbound steering front permits arbitrary changes to
a whole upper suffix at each tick. A finite stationary detector
is eventually completely determined by the underlying plate. -/
namespace Rule30.Quick.Seven.Library.Steer.Barrier

/-- At the transition from t to t+1 keep only the outputs strictly
below this site. All other outputs may be replaced independently. -/
def boundary (a : Int) (t : Nat) : Int :=
  a+↑(t/11:Nat)+43-↑(t%11:Nat)

structure Follows (z : Nat → Row) (a : Int) : Prop where
  start : Present (z 0) a true
  low : ∀ t i,i<boundary a t → z (t+1) i=step (z t) i

variable {x : Row} {z y : Nat → Row} {a r : Int} {t : Nat}

theorem ordinary (p : Present x a true) : Follows (run x) a :=
  ⟨p,fun _ _ _ => rfl⟩

theorem Follows.relative (h : Follows z a) (k n : Nat) (l : n≤11)
    (i : Int) (e : i<a+↑k+44-↑n) :
    z (11*k+n) i=run (z (11*k)) n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [←Nat.add_assoc,h.low _ _ (by unfold boundary;omega),run,step,step]
    rw [ih (by omega) _ (by omega),ih (by omega) i (by omega),ih (by omega) (i+1) (by omega)]

theorem Follows.renew (h : Follows z a) (k : Nat) :
    Present (z (11*k)) (a+↑k) true := by
  induction k with
  | zero => simpa using h.start
  | succ k ih =>
    have u : Present (run (z (11*k)) 11) (a+↑k+1) true := ih.next
    rw [Nat.mul_succ,Int.natCast_succ,←Int.add_assoc]
    constructor
    · intro i li
      rw [h.relative k 11 (by decide) _ (by omega)]
      exact u.below _ li
    intro i li
    change i<32 at li
    rw [h.relative k 11 (by decide) _ (by omega)]
    exact u.window i li

theorem Follows.plate (h : Follows z a) (t : Nat) (i : Int)
    (l : i+↑(t%11:Nat)<a+↑(t/11:Nat)) :
    z t i=wall (a+25*↑t) i := by
  have d := h.relative (t/11) (t%11) (by omega) i (by omega)
  rw [Nat.div_add_mod] at d
  rw [d,(h.renew (t/11)).shield _ _ l]
  unfold wall base
  congr 2
  omega

def limit (a r : Int) := 11*(r-a+11).toNat

theorem Follows.passed (h : Follows z a) (l : limit a r≤t) :
    ∀ i≤r,z t i=wall (a+25*↑t) i := by
  intro i e
  exact h.plate t i (by unfold limit at l;omega)

theorem Follows.identical (h : Follows z a) (g : Follows y a) (l : limit a r≤t) :
    ∀ i≤r,z t i=y t i :=
  fun i e => (h.passed l i e).trans (g.passed l i e).symm

def last (f : Detector) := f.start+↑f.pattern.length-1
def cutoff (a : Int) (f : Detector) := limit a (last f)

theorem reads {x y : Row} (f : Detector)
    (e : ∀ i,f.start≤i → i≤last f → x i=y i) : f.fires x ↔ f.fires y := by
  have a (i : Fin f.pattern.length) : x (f.start+↑i.val)=y (f.start+↑i.val) :=
    e _ (by omega) (by unfold last;omega)
  exact ⟨fun h i => (a i).symm.trans (h i),fun h i => (a i).trans (h i)⟩

theorem Follows.stationary (h : Follows z a) {f : Detector} (l : cutoff a f≤t) :
    f.fires (z t) ↔ f.fires (wall (a+25*↑t)) :=
  reads f fun i _ e => h.passed l i e

theorem Follows.reduced (h : Follows z a) {f : Detector} (l : cutoff a f≤t) :
    f.fires (z t) ↔ f.fires (z (cutoff a f+(t-cutoff a f)%137)) := by
  rw [h.stationary l,h.stationary (Nat.le_add_right ..)]
  apply reads
  intro i _ _
  unfold wall base
  congr 2
  omega

theorem Follows.periodic (h : Follows z a) {f : Detector} (l : cutoff a f≤t) :
    f.fires (z (t+137)) ↔ f.fires (z t) := by
  rw [h.stationary (by omega),h.stationary l]
  apply reads
  intro i _ _
  unfold wall base
  congr 2
  omega

theorem Follows.finite (h : Follows z a) (f : Detector) :
    (∃ t,f.fires (z t)) ↔ ∃ t<cutoff a f+137,f.fires (z t) := by
  constructor
  · rintro ⟨u,g⟩
    by_cases l : u<cutoff a f
    · exact ⟨u,by omega,g⟩
    exact ⟨_,by omega,(h.reduced (by omega : cutoff a f≤u)).mp g⟩
  rintro ⟨u,_,g⟩
  exact ⟨u,g⟩

theorem finite (p : Present x a true) (f : Detector) :
    f.eventually x ↔ ∃ t<cutoff a f+137,f.fires (run x t) :=
  (ordinary p).finite f

end Rule30.Quick.Seven.Library.Steer.Barrier
