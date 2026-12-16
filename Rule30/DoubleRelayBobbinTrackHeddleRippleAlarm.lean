import Rule30.DoubleRelayBobbinTrackHeddleRippleReport

/-! A four-tick asynchronous detector with no exceptions at either seam.
It can start at any time after the first firing and keep reporting. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Ripple
open Center.Reverse (word short)
open Switch (Cell)
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 1900

variable {x : Row} {n : Nat}

private theorem risingHit (t : Nat) :
    Hold.hit rising t ↔ 22≤t ∧ t%11=0 := by
  by_cases g : 22≤t
  · have e (d : Nat) (l : 22≤d) : rising d=Hold.out true d := by
      rw [rising,if_neg (by omega),if_neg (by omega)]
    have p : ∀i : Fin 11,Hold.hit (Hold.out true) i.val ↔ i.val=0 := by
      unfold Hold.hit;decide +kernel
    rw [Hold.hit,e _ g,e _ (by omega),e _ (by omega),e _ (by omega)]
    simpa only [g,true_and,Hold.hit,Hold.out,Nat.mod_mod,Nat.mod_add_mod]
      using p ⟨t%11,by omega⟩
  have p : ∀i : Fin 22,¬ Hold.hit rising i.val := by
    unfold Hold.hit;decide +kernel
  simp only [g,false_and,iff_false]
  exact p ⟨t,by omega⟩

theorem Launch.alarm (h : Launch x) (t : Nat) :
    Hold.hit (sample x) t ↔ 22≤t ∧ t%11=0 := by
  rw [show sample x=rising from funext h.trace,risingHit]

private theorem offset (x : Row) (s t : Nat) :
    Hold.hit (sample x) (s+t) ↔ Hold.hit (sample (run x s)) t := by
  simp only [Hold.hit,sample,←run_add,Nat.add_assoc]

private theorem none (h : Guard x) (i : Nat) (l : i<11) : ¬ Hold.hit (sample x) i := by
  have p : ∀k : Fin 11,¬ Hold.hit (Hold.out false) k.val := by
    unfold Hold.hit;decide +kernel
  rw [Hold.hit,h.quiet _ (by omega),h.quiet _ (by omega),
    h.quiet _ (by omega),h.quiet _ (by omega)]
  exact p ⟨i,l⟩

private theorem silentBefore (h : Guard x) (t : Nat)
    (p : ∀i<t/11,fired (visit x i)=false) : ¬ Hold.hit (sample x) t := by
  have a := none (h.through p) (t%11) (by omega)
  rw [visit,←offset,show 11*(t/11)+t%11=t by omega] at a
  exact a

theorem Guard.permanent (h : Guard x) (p : ∀i,fired (visit x i)=false) (t : Nat) :
    sample x t=Hold.out false t ∧ ¬ Hold.hit (sample x) t := by
  refine ⟨?_,silentBefore h t (fun i _ => p i)⟩
  have a := (h.through (n:=t/11) (fun i _ => p i)).quiet (t%11) (by omega)
  rw [sample,visit,←run_add,show 11*(t/11)+t%11=t by omega,Hold.out,Nat.mod_mod] at a
  exact a

theorem Guard.launch (h : Guard x) (p : First x n) : Launch (visit x (n+1)) := by
  have a := (h.through p.1).step.2
  rw [p.2,if_pos rfl] at a
  rw [nextVisit];exact a

/-- This includes the three windows that straddle the end of a
waiting turn. Both samples of the qualifying pair precede every hit. -/
theorem Guard.alarm (h : Guard x) (p : First x n) (t : Nat) :
    Hold.hit (sample x) t ↔ 11*(n+3)≤t ∧ t%11=0 := by
  by_cases g : t<11*(n+1)
  · have a := silentBefore h t (fun i l => p.1 i (by omega))
    exact iff_of_false a (by omega)
  have a := (h.launch p).alarm (t-11*(n+1))
  rw [visit,←offset,show 11*(n+1)+(t-11*(n+1))=t by omega] at a
  rw [a];omega

/-- The edge between silence and a train of recurring positive readings
is recovered without iterating the source or knowing a witness in advance. -/
theorem Guard.existential (h : Guard x) :
    (∃t,Hold.hit (sample x) t) ↔ ∃i,fired (visit x i)=true := by
  constructor
  · rintro ⟨t,e⟩
    apply Classical.byContradiction
    intro g
    have p : ∀i,fired (visit x i)=false := by
      intro i
      cases m : fired (visit x i)
      · rfl
      exact (g ⟨_,m⟩).elim
    exact (h.permanent p t).2 e
  rintro ⟨i,e⟩
  have q (m : Nat) (a : fired (visit x m)=true) : ∃n,First x n := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases g : ∀j<m,fired (visit x j)=false
      · exact ⟨m,g,a⟩
      have z : ∃j<m,fired (visit x j)=true := by
        apply Classical.byContradiction
        intro u
        apply g
        intro j l
        cases f : fired (visit x j)
        · rfl
        exact (u ⟨j,l,f⟩).elim
      obtain ⟨j,l,f⟩ := z
      exact ih j l f
  obtain ⟨n,p⟩ := q i e
  exact ⟨_,(h.alarm p (11*(n+3))).mpr ⟨Nat.le_refl _,by omega⟩⟩

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Ripple
