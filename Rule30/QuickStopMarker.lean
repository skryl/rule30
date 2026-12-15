import Rule30.QuickStopCode

/-! The isolated eastern one distinguishes all size classes
on full orbit rows. An odd multiple of its earlier travel time
retains a discrepancy on a ray just behind the one. -/
namespace Rule30.Quick.Stop.Plan

private def blank : Row := fun _ => false

private theorem still (t : Nat) : run blank t=blank := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih];rfl

private theorem marker (p : Plan) : Rightmost p.board blank p.stop := by
  have a : 0<2^p.depth := Nat.two_pow_pos _
  have l : (35:Int)<p.stop := by unfold stop;omega
  constructor
  · rw [p.eastern _ l,decide_eq_true rfl];change true≠false;decide
  intro i h
  rw [p.eastern _ (by omega),decide_eq_false (by omega)]
  rfl

private theorem end_at (p : Plan) (t : Nat) :
    Rightmost (run p.board t) blank (↑p.stop+↑t) := by
  have a := (marker p).after t
  rwa [still] at a

private theorem retreat (p : Plan) (t : Nat) :
    ∀ i : Int,35+↑t<i → i≤↑p.stop-↑t →
      run p.board t i=decide (i=↑p.stop-↑t) := by
  induction t with
  | zero =>
    intro i l _
    simp only [Int.natCast_zero,Int.add_zero,Int.sub_zero,run] at *
    exact p.eastern i l
  | succ t ih =>
    intro i l e
    rw [run,step,ih _ (by omega) (by omega),ih _ (by omega) (by omega),
      ih _ (by omega) (by omega),decide_eq_false (by omega : i-1≠↑p.stop-↑t),
      decide_eq_false (by omega : i≠↑p.stop-↑t)]
    by_cases y : i+1=↑p.stop-↑t
    · simp [localRule,y,show i=↑p.stop-↑(t+1:Nat) by omega] <;> omega
    simp [localRule,y,show i≠↑p.stop-↑(t+1:Nat) by omega] <;> omega

private def moved (x : Row) (n : Nat) : Row := fun i => run x n (i+↑n)

private theorem travel (x : Row) (n t : Nat) (i : Int) :
    run (moved x n) t i=run x (n+t) (i+↑n) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,step,ih,ih,ih,←Nat.add_assoc,run,step,
      show i-1+↑n=i+↑n-1 by omega,show i+1+↑n=i+↑n+1 by omega]

private theorem odd {x : Row} {n : Nat} {i : Int}
    (h : Rightmost x (moved x n) i) (k : Nat) :
    x i≠moved x (n*(2*k+1)) i := by
  have flip (j : Nat) : moved x (n*j) i≠moved x (n*(j+1)) i := by
    have w := (h.after (n*j)).1
    rw [travel,show n+n*j=n*(j+1) by rw [Nat.mul_succ,Nat.add_comm],Int.add_assoc,
      ←Int.natCast_add,show n*j+n=n*(j+1) by rw [Nat.mul_succ]] at w
    exact w
  induction k with
  | zero => simpa only [Nat.mul_zero,Nat.zero_add,Nat.mul_one] using h.1
  | succ k ih =>
    have b := flip (2*k+1)
    have c := flip (2*k+1+1)
    rw [show 2*(k+1)+1=2*k+1+1+1 by omega]
    exact (show ∀ a b c d : Bool,a≠b → b≠c → c≠d → a≠d by decide) _ _ _ _ ih b c

private theorem gap (p : Plan) (k : Nat) :
    ∃ i : Int,35<i ∧ i<↑p.stop ∧ p.board i≠moved p.board (2^p.depth*(2*k+1)) i := by
  let n := 2^p.depth
  have l : 0<n := Nat.two_pow_pos _
  have e : p.stop=35+3*n := rfl
  let j := (p.stop:Int)-2*↑n
  have r : 35<j ∧ j<p.stop := by unfold j;omega
  have v : p.board j≠moved p.board n j := by
    rw [moved,retreat _ _ _ (by omega) (by omega),p.eastern _ r.1,
      decide_eq_false (by omega),decide_eq_true (by omega)]
    decide
  have above (i : Int) (a : i≥p.stop) : p.board i=moved p.board n i := by
    rcases (show i=↑p.stop ∨ i>↑p.stop by omega) with rfl|b
    · have g := (marker p).1
      have y := (end_at p n).1
      exact (show ∀ a b : Bool,a≠false → b≠false → a=b by decide) _ _ g y
    change p.board i=run p.board n (i+↑n)
    rw [(marker p).2 _ b,(end_at p n).2 _ (by omega)];rfl
  obtain ⟨i,w⟩ := exists_rightmost (r:=p.stop) (fun g => v (congrFun g _))
    (fun z u => above _ (by omega))
  have u : j≤i := by
    apply Classical.byContradiction
    intro c
    exact v (w.2 _ (by omega))
  exact ⟨i,by omega,Int.lt_of_not_ge (fun c => w.1 (above _ c)),odd w k⟩

variable {p q : Plan} {t u : Nat}

theorem distance (h : p.depth<q.depth) : ∃ k,q.stop=p.stop+2^p.depth*(2*k+1) := by
  obtain ⟨n,e⟩ : ∃ n,q.depth=p.depth+(n+1) := ⟨q.depth-p.depth-1,by omega⟩
  refine ⟨3*2^n-2,?_⟩
  have a := Nat.two_pow_pos n
  have b : 3+ (2*(3*2^n-2)+1)=2^(n+1)*3 := by rw [Nat.pow_succ];omega
  rw [stop,stop,e,Nat.pow_add,show 3*2^p.depth=2^p.depth*3 by rw [Nat.mul_comm],
    Nat.add_assoc,←Nat.mul_add,b,←Nat.mul_assoc,Nat.mul_comm _ 3]
  ac_rfl

private theorem earlier (h : p.depth<q.depth) (a : run p.board t=run q.board u) : False := by
  have w := end_at p t
  rw [a] at w
  have b := w.unique (end_at q u)
  obtain ⟨k,l⟩ := distance h
  let n := 2^p.depth*(2*k+1)
  change q.stop=p.stop+n at l
  have e : t=n+u := by omega
  rw [e,run_add] at a
  have r : run p.board n=q.board := by
    apply Classical.byContradiction
    intro g
    apply run_ne_of_bounded (r:=q.stop) g _ u a
    intro i d
    rw [(end_at p n).2 i (by omega),(marker q).2 i d]
  obtain ⟨i,v,z,c⟩ := gap p k
  apply c
  change p.board i=run p.board n (i+↑n)
  rw [r,p.eastern _ v,q.eastern _ (by omega),
    decide_eq_false (by omega : i≠p.stop),decide_eq_false (by omega)]

theorem distinct (a : run p.board t=run q.board u) :
    p.depth=q.depth ∧ t=u ∧ p.board=q.board := by
  have d : p.depth=q.depth := by
    rcases Nat.lt_trichotomy p.depth q.depth with h|h|h
    · exact False.elim (earlier h a)
    · exact h
    exact False.elim (earlier h a.symm)
  have w := end_at p t
  rw [a] at w
  have b := w.unique (end_at q u)
  have e : p.stop=q.stop := by rw [stop,stop,d]
  have j : t=u := by omega
  subst u
  refine ⟨d,rfl,?_⟩
  apply Classical.byContradiction
  intro g
  apply run_ne_of_bounded (r:=p.stop) g _ t a
  intro i l
  rw [(marker p).2 _ l,(marker q).2 _ (by omega)]

theorem identity (a : run p.board t=run q.board u) (l : p.bits.length=q.bits.length) :
    p=q ∧ t=u := by
  obtain ⟨d,b,f⟩ := distinct a
  have c : p.bits=q.bits := by
    refine List.ext_getElem l ?_
    intro i j k
    have e := p.contact i
    rw [f,q.contact] at e
    simpa only [bit,List.getElem?_eq_getElem j,List.getElem?_eq_getElem k,
      Option.getD_some] using e.symm
  exact ⟨by cases p;cases q;congr,b⟩

end Rule30.Quick.Stop.Plan
