import Rule30.TagRelayStock

/-! A finite mixed script has both the repeated empty detector and
the single terminal detector. The timing argument includes histories
with a late diagnostic intervention inside a turn. -/
namespace Rule30.TagRelay.Stock
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Serial (finalDetector finalWord finalConfirmed)
open Permit (Trace heard)

structure History (p : Script) (n : Nat) (r : Trace) (s : Nat → Value) : Prop where
  stage : ∀k,k≤n → Ready (r (period*k)) p n k (s k)
  launch : ∀k,k≤n → r (period*k+965)=run (r (period*k)) 965
  column : ∀k,k≤n → ∀u,u<period ∨ k=n →
    r (period*k+u) sensor=run (r (period*k)) u sensor

def long (r : Trace) (t : Nat) := ∀u,u<69475 → r (t+u) sensor=beat 0 u
def marked (n : Nat) (s : Nat → Value) (t : Nat) :=
  ∃k,k≤n ∧ t=anchor k ∧ s k=4

variable {x : Row} {i : Value} {p : Script} {n k t : Nat} {r z : Trace} {s q : Nat → Value}

theorem Ready.history (h : Ready x p n 0 i) :
    History p n (run x) (value p i) :=
  ⟨fun _ b => h.atTurn b,fun _ _ => run_add ..,fun _ _ _ _ => by rw [run_add]⟩

theorem Ready.blank (h : Ready x p n k i) (l : k≤n) : run x 902 sensor=false := by
  by_cases d : k=n
  · subst k;exact h.end.blank
  have a := (Home.sent (y:=cold (arm 5752 ((p k).last (tape p n (k+1)))))
    (h.round (by omega))).base
  have e : run (Recurrent.frame x 25) 577 (-700)=run (fun _ => false) 577 (-700) := by
    apply light_cone
    intro j _ u
    rw [a _ (by omega),cold,if_neg (by omega)]
  have b (m : Nat) (j : Int) : run (fun _ => false) m j=false := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih => rw [run,step,ih,ih,ih];rfl
  rw [b] at e
  rw [show 902=13*25+577 by decide,resume]
  exact e

theorem Ready.shows (h : Ready x p n k 4) (l : k≤n) : detector.fires (run x 965) := by
  by_cases d : k=n
  · subst k;exact h.end.shows
  have a : Launched (start x) 5752 0 ((p k).last (tape p n (k+1))) :=
    (h.round (by omega)).signal
  rw [Home.fires]
  intro j v u
  change start x j=signal j
  rw [signal]
  split
  · rename_i m
    rw [a.2.1 _ m,arm,if_neg (by unfold rail;omega)]
  have w := a.2.2 j.toNat (by omega)
  rwa [show (0:Int)+↑j.toNat=j by omega] at w

theorem History.hears (h : History p n r s) (l : k≤n) (u : Nat) (b : u≤52117 ∨ k=n) :
    r (anchor k+u) sensor=beat (label (s k)) u := by
  rw [anchor,Nat.add_assoc,h.column k l _ (by unfold period;omega)]
  by_cases d : k=n
  · subst k;exact (h.stage _ l).end.beat _ (Or.inr rfl)
  have z := ((h.stage k l).round (by omega)).signal.free.hears (t:=u) (by unfold rail;omega)
  rw [start,Fir.view_run,Fir.view,←run_add] at z
  exact z

theorem History.pulse (h : History p n r s) (l : k≤n) :
    r (mark k) sensor=decide (s k≠4) := by
  rw [show mark k=anchor k+326 by unfold mark anchor;omega,h.hears l _ (Or.inl (by decide))]
  exact (by decide : ∀v : Value,beat (label v) 326=decide (v≠4)) _

theorem History.blank (h : History p n r s) (l : k≤n) : r (period*k+902) sensor=false := by
  rw [h.column k l _ (Or.inl (by decide))]
  exact (h.stage _ l).blank l

private theorem History.excluded (g : History p n r s) (l : k≤n) (h : heard r t)
    (a : t<anchor k) (b : anchor k≤t+17745) : False := by
  let v := anchor k-t
  have e : t+v=anchor k := by unfold v;omega
  apply conflict (label (s k)) (d:=v) (by omega)
  · intro j
    rw [←h _ (by omega),←Nat.add_assoc,e,g.hears l _ (Or.inl (by omega))]
  intro w
  rw [←h _ (by omega),show t+(v-63)=period*k+902 by unfold anchor at *;omega,g.blank l]

theorem History.vertical (g : History p n r s) (t : Nat) : heard r t ↔ marked n s t := by
  constructor
  · intro h
    have l : 965≤t := by
      apply Decidable.byContradiction
      intro q
      exact g.excluded (k:=0) (by omega) h (by unfold anchor;omega) (by unfold anchor;omega)
    let b := min ((t-965)/period) n
    have a : b≤n ∧ anchor b≤t ∧ (b<n → t<anchor (b+1)) := by unfold b anchor period;omega
    have c : t≤anchor b+51791 ∨ b=n := by
      apply Decidable.byContradiction
      intro q
      have u := a.2.2 (by omega)
      exact g.excluded (by omega) h u (by unfold anchor period at *;omega)
    have w := sync (label (s b)) (t-anchor b) (by
      intro j
      rw [←g.hears a.1 _ (by omega),←Nat.add_assoc,Nat.add_sub_of_le a.2.1]
      exact h _ (by omega))
    exact ⟨b,a.1,by omega,distinct _ _ w.2⟩
  rintro ⟨j,l,rfl,e⟩ u d
  rw [g.hears l _ (Or.inl (by omega)),e]
  rfl

theorem History.finalVertical (g : History p n r s) (t : Nat) :
    long r t ↔ t=anchor n ∧ s n=4 := by
  constructor
  · intro h
    obtain ⟨j,l,rfl,z⟩ := (g.vertical t).mp (fun u d => h _ (by omega))
    have a : j=n := by
      apply Decidable.byContradiction
      intro q
      have b := g.blank (k:=j+1) (by omega)
      rw [show period*(j+1)+902=anchor j+69474 by unfold anchor period;omega,
        h _ (by decide),show beat 0 69474=true by decide] at b
      contradiction
    subst j
    exact ⟨rfl,z⟩
  rintro ⟨rfl,e⟩ u _
  rw [g.hears (Nat.le_refl _) _ (Or.inr rfl),e]
  rfl

theorem History.shows (g : History p n r s) (h : marked n s t) : detector.fires (r t) := by
  obtain ⟨j,l,rfl,e⟩ := h
  have a := g.stage j l
  rw [e] at a
  rw [anchor,g.launch j l]
  exact a.shows l

theorem History.release (g : History p n r s) (h : s n=4) :
    finalDetector.fires (r (anchor n)) := by
  have a := (g.stage n (Nat.le_refl _)).end
  rw [h] at a
  rw [anchor,g.launch n (Nat.le_refl _)]
  exact (a.finalSpatial _).mpr ⟨rfl,rfl⟩

theorem Ready.spatial (g : Ready x p n 0 i) (t : Nat) :
    detector.fires (run x t) ↔ marked n (value p i) t :=
  ⟨fun h => (g.history.vertical _).mp (confirmed h),g.history.shows⟩

theorem Ready.finalSpatial (g : Ready x p n 0 i) (t : Nat) :
    finalDetector.fires (run x t) ↔ t=anchor n ∧ value p i n=4 := by
  refine ⟨fun h => (g.history.finalVertical _).mp (finalConfirmed h),?_⟩
  rintro ⟨rfl,e⟩
  exact g.history.release e

theorem History.compare (g : History p n r s) (h : History p n z q) (t : Nat) :
    r t sensor≠z t sensor ↔ ∃j,j≤n ∧ t=mark j ∧ (s j=4 ↔ q j≠4) := by
  constructor
  · intro d
    let m := min (t/period) n
    let u := t-period*m
    have a : m≤n ∧ t=period*m+u ∧ (u<period ∨ m=n) := by simp only [u,m,period];omega
    have e : u=1291 := by
      apply Decidable.byContradiction
      intro w
      apply d
      rw [a.2.1,g.column _ a.1 _ a.2.2,h.column _ a.1 _ a.2.2]
      exact (g.stage m a.1).same (h.stage m a.1) a.1 a.2.2 w
    have b : t=mark m := by rw [e] at a;exact a.2.1
    rw [b,g.pulse a.1,h.pulse a.1] at d
    refine ⟨m,a.1,b,?_⟩
    by_cases u : s m=4 <;> by_cases v : q m=4 <;> simp_all
  rintro ⟨j,l,rfl,u⟩
  rw [g.pulse l,h.pulse l]
  by_cases a : s j=4 <;> by_cases b : q j=4 <;> simp_all

end Rule30.TagRelay.Stock
