import Rule30.CompassGrowthCounterRacePairTagDelay

/-!
The one-column detector looks for three successive highs at site 4.
It needs no command number or clock phase. Before a report, a single
extra high is permitted at the approaching western front.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
open Cancel (meet)
open Queue.Flare (bit)

def triple (z : Row) (t : Nat) :=
  run z t 4=true ∧ run z (t+1) 4=true ∧ run z (t+2) 4=true

def flash (z : Row) (t : Nat) := ∃u,t=u+2 ∧ triple z u
def reports (z : Row) (t : Nat) := flash z t ∧ ∀i<t,¬flash z i
def regular (z : Row) (t : Nat) := t%11≠1 → run z t 4=clock t
def litPhase (t : Nat) := t%11=1 ∨ clock t=true

variable {z : Row} {t n s : Nat}

theorem regular.on (h : regular z t) (e : run z t 4=true) : litPhase t := by
  by_cases a : t%11=1
  · exact .inl a
  exact .inr ((h a).symm.trans e)

private theorem mod_phase (a b : Nat) (h : a%11=b%11) : litPhase a ↔ litPhase b := by
  rw [litPhase,litPhase,h,clock,clock,Queue.Flare.same (j:=16+39*↑b) (by omega)]

theorem rhythm (a : regular z t) (b : regular z (t+1)) (c : regular z (t+2)) :
    ¬triple z t := by
  rintro ⟨h,i,j⟩
  have p := (by unfold litPhase;decide +kernel : ∀k : Fin 11,
    ¬(litPhase k.val ∧ litPhase (k.val+1) ∧ litPhase (k.val+2))) ⟨t%11,by omega⟩
  dsimp only at p
  exact p ⟨(mod_phase _ _ (by omega)).mp (a.on h),
    (mod_phase _ _ (by omega)).mp (b.on i),(mod_phase _ _ (by omega)).mp (c.on j)⟩

theorem on_time (a : ∀t≤s,regular z t) (g : ∀j≤12,run z (s+j) 4=sample j) :
    reports z (s+12) := by
  constructor
  · exact ⟨s+10,by omega,g 10 (by decide),g 11 (by decide),g 12 (by decide)⟩
  rintro i e ⟨t,rfl,h⟩
  by_cases v : t+2≤s
  · exact rhythm (a _ (by omega)) (a _ (by omega)) (a _ v) h
  obtain ⟨x,y,w⟩ := h
  by_cases b : t<s
  · have m : s=t+1 := by omega
    have d := g 0 (by decide)
    rw [Nat.add_zero,m,y] at d
    contradiction
  let j := t-s
  have p : j<10 := by unfold j;omega
  have q := (by decide +kernel : ∀u : Fin 10,
    ¬(sample u.val=true ∧ sample (u.val+1)=true ∧ sample (u.val+2)=true)) ⟨j,p⟩
  dsimp only at q
  rw [←g j (by omega),←g (j+1) (by omega),←g (j+2) (by omega),
    ←Nat.add_assoc,←Nat.add_assoc,show s+j=t by unfold j;omega] at q
  exact q ⟨x,y,w⟩

theorem early (k : Kind) (e : t≤meet n) : regular (board n k) t := by
  intro h
  have a := fields n k
  by_cases b : t+3≤meet (west n k)
  · rw [ahead (by unfold Cancel.right;omega)
      (by unfold head;unfold meet Cancel.base at e;omega),periodic,clock]
    congr 1
    omega
  have u : t≤meet (west n k) := by unfold meet Cancel.base at *;omega
  have v : t≤meet (east n k) := by unfold meet Cancel.base at *;omega
  have m : t+1=meet (west n k) ∨ t=meet (west n k) := by unfold meet Cancel.base at *;omega
  rw [board,Cancel.beneath u v (by decide),clock]
  rcases m with e|e
  · have d := Cancel.trace _ (by decide : 1≤8) e 4 (by decide)
    rw [show (9:Int)-↑(1:Nat)-↑(4:Nat)=4 by decide] at d
    rw [d,Queue.Flare.same (j:=94) (by unfold meet Cancel.base at e;omega)]
    decide
  rw [e,(Cancel.under _).1,Queue.Flare.same (j:=133) (by unfold meet Cancel.base;omega)]
  decide

theorem forever (n t : Nat) : regular (board n (some true)) t := by
  by_cases h : t≤meet n
  · exact early _ h
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge h)
  intro _
  have f := (Cancel.caught n u).1 4 (by decide)
  rw [run_add]
  change run (Cancel.observed n n n) u 4=_
  rw [f,clock]
  apply Queue.Flare.same
  unfold Cancel.color meet Cancel.base
  omega

theorem quiet (n t : Nat) : ¬flash (board n (some true)) t := by
  rintro ⟨i,_,h⟩
  exact rhythm (forever n i) (forever n _) (forever n _) h

theorem short_report (n : Nat) : reports (board n none) (turn n+11) := by
  rw [show turn n+11=tap n 0+12 by unfold turn count tap meet Cancel.base;omega]
  apply on_time
  · intro t e _
    rw [ahead (by simp only [Cancel.right,west,meet,Cancel.base] at *;unfold tap meet Cancel.base at e;omega)
      (by simp only [head,east];unfold tap meet Cancel.base at e;omega),periodic,clock]
    congr 1
    omega
  intro j h
  rw [board,Cancel.ahead _ _ _ (by simp only [west,Cancel.right,meet,Cancel.base,tap];omega),run_add]
  exact (light _).column h

theorem long_report (n : Nat) : reports (board n (some false)) (turn n+22) := by
  rw [show turn n+22=tap n 1+12 by unfold turn count tap meet Cancel.base;omega]
  apply on_time _ (late_sample _)
  intro t e
  by_cases h : t≤meet n
  · exact early _ h
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge h)
  exact fun _ => late_clock _ _ (by unfold tap at e;omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
