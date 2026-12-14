import Rule30.QuickLibrarySteerWord

/-!
A stationary comparison watches for a returning marker. It checks two
fixed sites one substrate period apart, at every tick. Its correctness
does not require externally supplied phase, arrival time, or residue.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor

def reports (x : Row) : Prop := x (-137) ≠ x 0
def detects (x : Row) : Prop := ∃ t, reports (run x t)
def done (w : Nat) : Prop := trigger w = true

variable {j : Int} {x : Row} {t w : Nat}

theorem match_wall (j : Int) (t : Nat) :
    run (wall j) t (-137) = run (wall j) t 0 := by
  rw [run_wall,wall,wall,←cycle (-137-(j+25*↑t))]
  congr 1
  omega

/-- Continued silence forces the entire left half to remain pristine. -/
theorem untouched (start : ∀ i≤0, x i = wall j i)
    (quiet : ∀ u≤t, ¬ reports (run x u)) :
    ∀ i≤0, run x t i = run (wall j) t i := by
  induction t with
  | zero => exact start
  | succ t ih =>
    have h := ih (fun u hu => quiet u (by omega))
    have neg : ∀ i<0, run x (t+1) i=run (wall j) (t+1) i := by
      intro i hi
      rw [run,run,step,step,h _ (by omega),h _ (by omega),h _ (by omega)]
    intro i hi
    by_cases e : i<0
    · exact neg _ e
    have eq : run x (t+1) (-137)=run x (t+1) 0 :=
      Classical.byContradiction (quiet _ (by omega))
    rw [show i=0 by omega,←eq,neg _ (by decide),match_wall]

/-- The return can be late, but cannot avoid the comparison. -/
theorem returns (h : Present x j false) (hj : 0<j) :
    ∃ u≤65*((j.toNat+18)/19), reports (run x u) := by
  let n := (j.toNat+18)/19
  apply Classical.byContradiction
  intro silent
  have clear : ∀ u≤65*n, ¬ reports (run x u) :=
    fun u le event => silent ⟨u,le,event⟩
  have m : Present (run x (65*n)) (j-19*↑n) false := by
    have q := h.repeat n
    rw [show j-19*↑n=j+(-19)*↑n by omega]
    exact q
  have same := untouched (j:=j) (fun i _ => h.below i (by omega)) clear
    (j-19*↑n) (by unfold n; omega)
  rw [m.read.1,run_wall,wall,base,
    show (j-19*↑n-(j+25*↑(65*n:Nat)))%137=0 by omega] at same
  contradiction

theorem Ready.quiet (h : Ready x j w) (far : 11≤j) (lt : t<11) :
    ¬ reports (run x t) := by
  have below : ∀ i≤0, run x t i=run (wall j) t i :=
    fun _ _ => light_cone (fun k _ _ => h.head.rail k (by omega))
  exact fun e => e ((below _ (by decide)).trans ((match_wall j t).trans (below _ (by decide)).symm))

theorem Ready.fires (h : Ready x j w) (far : 19≤j) (on : done w) :
    ∃ t≤153+65*(((j-11).toNat+18)/19), reports (run x t) := by
  rcases h.turn on with early|late
  · obtain ⟨u,hu,event⟩ := returns early (by omega)
    exact ⟨142+u,by omega,by rw [run_add]; exact event⟩
  obtain ⟨u,hu,event⟩ := returns late (by omega)
  exact ⟨153+u,by omega,by rw [run_add]; exact event⟩

theorem correct (h : Ready x j w) (far : 19≤j) :
    Halts advance done w ↔ detects x := by
  constructor
  · rintro ⟨n,hn⟩
    induction n generalizing x j w with
    | zero =>
      obtain ⟨u,_,event⟩ := h.fires far hn
      exact ⟨u,event⟩
    | succ n ih =>
      cases e : trigger w with
      | true =>
        obtain ⟨u,_,event⟩ := h.fires far e
        exact ⟨u,event⟩
      | false =>
        obtain ⟨u,event⟩ := ih (h.next e) (by omega) hn
        exact ⟨11+u,by rw [run_add]; exact event⟩
  rintro ⟨u,event⟩
  induction u using Nat.strongRecOn generalizing x j w with
  | ind u ih =>
    cases e : trigger w with
    | true => exact ⟨0,e⟩
    | false =>
      have ge : 11≤u := Nat.le_of_not_gt (fun lt => h.quiet (by omega) lt event)
      have later : reports (run (run x 11) (u-11)) := by
        rwa [←run_add,Nat.add_sub_of_le ge]
      obtain ⟨n,hn⟩ := ih (u-11) (by omega) (h.next e) (by omega) later
      exact ⟨n+1,hn⟩

def word (w n : Nat) := iterateSource advance w n
def live (w n : Nat) : Prop := ∀ k<n, ¬ done (word w k)

/-- All earlier physical passes read and replace the same logical word.
The monitor remains silent throughout these passes, including interstitial ticks. -/
theorem Ready.passes (h : Ready x j w) (far : 19≤j) {n : Nat} (l : live w n) :
    Ready (run x (11*n)) (j+↑n) (word w n) ∧
      ∀ t<11*n, ¬ reports (run x t) := by
  induction n generalizing x j w with
  | zero => simpa [word,iterateSource,run] using h
  | succ n ih =>
    have off : trigger w=false := by
      cases e : trigger w with
      | false => rfl
      | true => exact False.elim (l 0 (by omega) e)
    have more : live (advance w) n := fun k hk => l (k+1) (by omega)
    obtain ⟨ready,quiet⟩ := ih (h.next off) (by omega) more
    constructor
    · rw [show 11*(n+1)=11+11*n by omega,run_add,show j+↑(n+1)=j+1+↑n by omega]
      exact ready
    intro t ht
    by_cases lt : t<11
    · exact h.quiet (by omega) lt
    rw [show t=11+(t-11) by omega,run_add]
    exact quiet _ (by omega)

end Rule30.Quick.Seven.Library.Steer.Motor
