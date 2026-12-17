import Rule30.LampFifthCopy

/-!
The detector and the future comparison are separate. The detector is
unchanged. A comparison makes just one substitution at the selected
date. Its two intervening writes still give high gates and high pairs.
-/
namespace Rule30.Quick.LampFifth

open LampLag (Candidate restore)
open LampLoop (Short Cycle)
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

def atTick (u : Row) := date (run u 2)

/-- The two high outputs before the third alarm are unchanged. At the
third gate the actual low becomes a high, changing the next start. -/
structure Response (u : Row) (t : Nat) (v : Row) : Prop where
  actual : Cycle u
  change : run u t 5≠run u (t-1) 5
  replace : v=restore 5 (run u (t-1)) (run u t)
  first : First v t
  middle : Short (run v (8-t))
  final : Short (run v (16-t))
  actualGates : ∀ n<3, High (run u (8*(n+1))) ↔ n<2
  gates : ∀ n<3, (gate true).fires (run v (8*n+7-t)) ∧ High (run v (8*(n+1)-t))
  silent : ∀ d, t≤d → d≤23 → ¬alarm.fires (run v (d-t))
  starts : ∀ d, t≤d → d≤25 →
    (Pace.clocked.fires (run v (d-t)) ↔ d=9 ∨ d=17 ∨ d=25)
  timing : alarm.fires (run u 23) ∧ ¬Pace.clocked.fires (run u 25) ∧
    Pace.clocked.fires (run u 33) ∧ Pace.clocked.fires (run v (25-t))

variable {x t : Nat}

private theorem early (p : Ready x) (a : 3≤t) (d : Nat) (k : t≤d) (l : d<8) :
    ¬Pace.clocked.fires (run (copy (row x) 5 t) (d-t)) ∧
    (d<7 → ¬alarm.fires (run (copy (row x) 5 t) (d-t))) := by
  have e : run (copy (row x) 5 t) (d-t) =
      state d (sweep (sweep x t ^^^ 2^4) (d-t)) := by
    rw [copy,p.partial t (by omega),show (5:Int)=1+↑(4:Nat) by decide,altered,
      advance _ _ _ (by omega),show t+(d-t)=d by omega]
  have r : Pace.Sync (state d (sweep (sweep x t ^^^ 2^4) (d-t))) ↔ d=1 :=
    (show ∀ i : Fin 8, Pace.Sync (state i.val 0) ↔ i.val=1 by
      unfold Pace.Sync; decide +kernel) ⟨d,l⟩
  rw [e,Pace.fires,r]
  refine ⟨fun q => by have := q.1;omega,?_⟩
  intro f u
  have h := ((gate_iff _ _).mp u).1
  rw [center,clock,decide_eq_true (by omega)] at h
  contradiction

private theorem continuation (p : Ready x) (lo : 3≤t) (l : t≤7)
    (q : success x 4 t=true) :
    let v := copy (row x) 5 t
    (∀ d, t≤d → d≤23 → ¬alarm.fires (run v (d-t))) ∧
    (∀ d, 8≤d → d≤25 → (Pace.clocked.fires (run v (d-t)) ↔ d=9 ∨ d=17 ∨ d=25)) := by
  let v := copy (row x) 5 t
  have f : First v t := ((success_iff p 4 l).mp q).1
  simp only [success,Bool.and_eq_true,Bool.not_eq_true'] at q
  let y := after x 4 t
  have a : Pace.Active y := LampLag.active q.1.1.2
  have b : Pace.Active (Quick.next y) := LampLag.active q.1.2
  have c : enable (Quick.next (Quick.next y))=true := by
    rw [b.1.update]
    change (!mark (Quick.next y))=true
    rw [show mark (Quick.next y)=false from q.2];rfl
  have en : ∀ n<3, enable (word y n)=true := by
    intro n g
    have : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases this with rfl|rfl|rfl
    · exact a.2
    · exact b.2
    exact c
  have e : run v (8-t)=row y := pass p 4 l q.1.1.1
  change (∀ d, t≤d → d≤23 → ¬alarm.fires (run v (d-t))) ∧ _
  constructor
  · intro d k r g
    by_cases w : d<7
    · exact (early p lo d k (by omega)).2 w g
    by_cases w : d=7
    · subst d
      exact Bool.noConfusion (((gate_iff _ _).mp f.1).2.2.symm.trans
        ((gate_iff _ _).mp g).2.2)
    have z := a.1.gates false ((d-8)/8) ((d-8)%8) (by omega)
    rw [show 8*((d-8)/8)+(d-8)%8=d-8 by omega,en _ (by omega)] at z
    rw [show d-t=8-t+(d-8) by omega,run_add,e] at g
    exact Bool.noConfusion (z.mp g).2
  intro d k r
  change Pace.clocked.fires (run v (d-t)) ↔ _
  rw [show d-t=8-t+(d-8) by omega,run_add,e,Pace.timing a.1,en _ (by omega)]
  simp only [and_true]
  omega

theorem response (p : Candidate x) (a : 3≤t) (l : t≤7) (h : works x 4 t=true) :
    Response (row x) t (copy (row x) 5 t) := by
  let v := copy (row x) 5 t
  have c := LampLag.cycle p.1 p.2
  obtain ⟨d,e⟩ := (works_iff p.1.1 4 l).mp h
  rw [works,Bool.and_eq_true] at h
  obtain ⟨f,g⟩ := continuation p.1.1 a l h.2
  have starts : ∀ n, t≤n → n≤25 → (Pace.clocked.fires (run v (n-t)) ↔
      n=9 ∨ n=17 ∨ n=25) := by
    intro n k b
    by_cases u : n<8
    · exact iff_of_false (early p.1.1 a n k u).1 (by omega)
    exact g n (by omega) b
  have s := h.2
  simp only [success,Bool.and_eq_true,Bool.not_eq_true'] at s
  let y := after x 4 t
  have r : run v (8-t)=row y := pass p.1.1 4 l s.1.1.1
  have u : Pace.Active y := LampLag.active s.1.1.2
  have b : Pace.Active (Quick.next y) := LampLag.active s.1.2
  have m : Short (run v (8-t)) := by
    rw [r]
    apply LampLoop.short u
    have z := b.2
    rw [u.1.update,nand,Bool.not_eq_true'] at z
    exact z
  have n : Short (run v (16-t)) := by
    rw [show 16-t=8-t+8 by omega,run_add,r,u.1.pass]
    exact LampLoop.short b s.2
  have actual := c.dates
  refine ⟨c,d,(LampLag.restore_ne _ _ _ (Ne.symm d)).symm,e.1,m,n,?_,?_,f,starts,
    actual.2.2.2.1,actual.2.2.2.2.1,actual.2.2.2.2.2,
    (starts 25 (by omega) (by decide)).mpr (by decide)⟩
  · intro i j
    have : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases this with rfl|rfl|rfl
    · exact iff_of_true c.first.copies (by decide)
    · have w := c.middle.copies
      rw [←run_add] at w
      exact iff_of_true w (by decide)
    have w := c.turn.actual.copies.1
    rw [←run_add,←run_add] at w
    exact iff_of_false (fun z => Bool.noConfusion (w.symm.trans z.1)) (by decide)
  intro i j
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl
  · exact e.1
  · rw [show 8*1+7-t=8-t+7 by omega,show 8*(1+1)-t=8-t+8 by omega,
      run_add,run_add (copy (row x) 5 t)]
    exact ⟨m.shorter.1,m.copies⟩
  rw [show 8*2+7-t=16-t+7 by omega,show 8*(2+1)-t=16-t+8 by omega,
    run_add,run_add (copy (row x) 5 t)]
  exact ⟨n.shorter.1,n.copies⟩

theorem selected (p : Candidate x) :
    Response (row x) (atTick (row x)) (copy (row x) 5 (atTick (row x))) := by
  have q := future (run (row x) 2)
  apply response p q.1 q.2
  rw [physical p.1.1]
  exact correct p

end Rule30.Quick.LampFifth
