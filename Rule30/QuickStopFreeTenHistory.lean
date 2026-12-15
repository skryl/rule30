import Rule30.QuickStopFreeTenBranch

/-! Comparison with a single changed cell at a trial after
any number of misses. The clocks agree at site 3 for thirty-two
more ticks. Then exactly one shows the unexpected high. -/
namespace Rule30.Quick.Stop.Free.Port.Map.Ten
open Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor (Duet.edit)

def trace (x : Row) (k t : Nat) := Duet.edit x (11*k) 10 t

def marker (f : Nat → Row) (t : Nat) :=
  4≤t ∧ f (t-4) 3=true ∧ f (t-3) 3=true ∧ f (t-2) 3=true ∧ f (t-1) 3=false ∧ f t 3=true

def Break (f : Nat → Row) (t : Nat) :=
  (∀ u<t,f u 3=idle u) ∧
  (∀ u,marker f u ↔ u=t) ∧
  (∀ u,Port.Queue.alarm.fires (f u) ↔ u=t) ∧
  ∀ u,t≤u → ∃ d,d<34 ∧ f (u+d) 3≠f (u+d+11) 3

variable {x : Row} {k t d : Nat}

theorem one (x : Row) (k : Nat) (i : Int) :
    trace x k (11*k) i≠run x (11*k) i ↔ i=10 := by
  rw [trace,Duet.edit,if_neg (Nat.lt_irrefl _),Nat.sub_self,run,
    Rotor.Front.Pair.Compass.Queue.Flare.Copy.flip]
  by_cases h : i=10 <;> simp [h]

theorem after (x : Row) (l : 11*k≤t) :
    trace x k t=run (change (run x (11*k))) (t-11*k) := by
  rw [trace,Duet.edit,if_neg (by omega)];rfl

theorem wait (a : Primed x) (w : quick x=false) (t : Nat) (l : t<43) :
    run x t 3=idle t := by
  by_cases b : ∃ n,issued x n=true
  · obtain ⟨n,g⟩ := earliest b
    have e := duration_two g
    apply (a.break_at g).1
    by_cases h : n=0
    · subst n
      have v := launch g
      have q : choice x 0=3 := by
        change delay x=3
        have s := cases_delay x
        simp only [quick,decide_eq_false_iff_not] at w
        exact (s.resolve_left v).resolve_left w
      rw [arrival,q];omega
    omega
  exact a.running (k:=4) (fun j _ => Bool.eq_false_iff.mpr (fun y => b ⟨j,y⟩)) (by omega)

theorem fastOrdinary (a : Primed x) (w : quick x=true) : Loss x 32 := by
  have e : choice x 0=2 := of_decide_eq_true w
  refine loss a (k:=0) ⟨?_,by intro j l;omega⟩ (by rw [arrival,e])
  rw [issued,e];decide

private theorem noMarker {f : Nat → Row} (v : ∀ i≤t,f i 3=idle i) : ¬marker f t := by
  rintro ⟨l,u,r,w,b,d⟩
  have a : ∀ i : Fin 11,
      ¬(idle i.val=true ∧ idle (i.val+1)=true ∧ idle (i.val+2)=true ∧
        idle (i.val+3)=false ∧ idle (i.val+4)=true) := by
    unfold idle;decide +kernel
  have h := a ⟨(t-4)%11,by omega⟩
  rw [v _ (by omega)] at u r w b d
  unfold idle at *
  simp only [Nat.mod_mod,show ((t-4)%11+1)%11=(t-3)%11 by omega,
    show ((t-4)%11+2)%11=(t-2)%11 by omega,show ((t-4)%11+3)%11=(t-1)%11 by omega,
    show ((t-4)%11+4)%11=t%11 by omega] at h
  exact h ⟨u,r,w,b,d⟩

theorem receipt (a : Primed x) (h : ∀ j<k,issued x j=false)
    (z : 32≤d) (g : Loss (change (run x (11*k))) d) : Break (trace x k) (11*k+d) := by
  have v (u : Nat) (l : u<11*k+d) : trace x k u 3=idle u := by
    by_cases y : 11*k≤u
    · rw [after _ y,g.1 _ (by omega),idle,idle,show (u-11*k)%11=u%11 by omega]
    rw [trace,Duet.edit,if_pos (by omega),a.running h (by omega)]
  refine ⟨v,?_,?_,?_⟩
  · intro u
    by_cases p : u<11*k+4
    · exact iff_of_false (noMarker (fun i m => v _ (by omega))) (by omega)
    have w := g.2.1 (u-11*k)
    unfold reports at w
    rw [marker,after _ (show 11*k≤u-4 by omega),after _ (show 11*k≤u-3 by omega),
      after _ (show 11*k≤u-2 by omega),after _ (show 11*k≤u-1 by omega),after _ (by omega),
      show u-4-11*k=u-11*k-4 by omega,show u-3-11*k=u-11*k-3 by omega,
      show u-2-11*k=u-11*k-2 by omega,show u-1-11*k=u-11*k-1 by omega,
      show (4≤u)=(4≤u-11*k) by apply propext;omega,w];omega
  · intro u
    by_cases p : u<11*k
    · rw [trace,Duet.edit,if_pos p]
      exact iff_of_false (Port.Queue.protected_until a h _ p).2.2 (by omega)
    have m := active (a.visit h)
    have e : Port.Queue.alarm.fires (run (change (run x (11*k))) (u-11*k)) ↔
        reports (change (run x (11*k))) (u-11*k) := by
      rw [Port.Queue.alarm,m.spot,m.exact_word];rfl
    rw [after _ (by omega),e,g.2.1];omega
  intro u l
  obtain ⟨j,b,c⟩ := g.2.2.1 (u-11*k) (by omega)
  refine ⟨j,b,?_⟩
  rw [after _ (by omega),after _ (by omega),show u+j-11*k=u-11*k+j by omega,
    show u+j+11-11*k=u-11*k+j+11 by omega]
  exact c

end Rule30.Quick.Stop.Free.Port.Map.Ten
