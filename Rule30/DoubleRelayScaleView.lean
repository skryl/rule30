import Rule30.DoubleRelayScaleProgram

/-!
Exact timing of the source instruction table. Each transfer occupies
the same physical slot for either direction. In the second transfer
the doubling path issues one extra increment on each unit.
-/
namespace Rule30.Two.RelayScale
open Choice (board center distance)
open Ferry (payRow receiver)
open Feedback.Wall Recurrent

abbrev Ready (r : Row) (n : Nat) (j : Task) (g : Bool) (d : Nat) :=
  Ferry.Ready r n j.raw g d

inductive View : Config PC → Row → Prop where
  | start {r n j g d} (a : Ready r n j g d) :
      View (j.source g) (board r n d)
  | compare {r n x y g d} (a : Ready r n (.pair x y) g d) :
      View (second x y g) (run (board r n d) 5)
  | branch {r n q g d} (a : Ready r (n+1) (.send 0 q) g d) :
      View (RelayScale.branch q g) (run (board r (n+1) d) 4)
  | take {r n q d} (a : Ready r (n+1) (.send 0 q) true d) :
      View (Two.step program (RelayScale.branch q true)) (run (board r (n+1) d) 5)
  | pay {r n j g d} (a : Ready r (n+1) j g d) (p : j.next.pays=true) (f : Bool) :
      View (j.next.pending (j.raw.pick g ^^ f)) (payRow r n d f)
  | again {r n j g d} (a : Ready r (n+1) j g d)
      (f : Bool) (h : (j.next.pending (j.raw.pick g ^^ f)).pc=.twice) :
      View (Two.step program (j.next.pending (j.raw.pick g ^^ f))) (run (payRow r n d f) 1)
  | stop {r j d} (a : Ready r 0 j false d) :
      View (j.finish false) (run (board r 0 d) 8)
  | sink {z q} (a : ¬detector.eventually z) : View ⟨.sink,q,0⟩ z

variable {r z : Row} {j : Task} {n d : Nat} {g : Bool} {q : Config PC}

theorem done (a : Ready r 0 j g d) : View (j.finish g) (run (board r 0 d) 8) := by
  cases g
  · exact View.stop a
  apply View.sink
  rintro ⟨t,h⟩
  rw [← run_add,a.alarm,j.raw.empty _ a.exactSize.symm] at h
  exact Bool.noConfusion h.2

theorem pay (a : Ready r (n+1) j g d) (p : j.next.pays=true) :
    View (j.next.pending (j.raw.pick g)) (run (board r (n+1) d) 524) := by
  have w := View.pay a p false
  rw [Bool.xor_false] at w
  exact w

theorem afterPay (a : Ready r (n+1) j g d) (f : Bool) :
    View (j.next.source (j.raw.pick g ^^ f)) (run (payRow r n d f) 516) := by
  have h := a.feedback false f
  rw [Bool.xor_false,j.lower (by rw [← a.exactSize];omega)] at h
  rw [Ferry.resume]
  exact .start h

private theorem finish (v : View q z) (h : stopped program q) : detector.eventually z := by
  cases v with
  | @start _ _ j g _ _ => cases g <;> cases j <;> contradiction
  | @compare _ _ x y g _ _ => cases g <;> cases x <;> cases y <;> contradiction
  | branch => contradiction
  | take => contradiction
  | @pay r n j g d a p f =>
    cases e : j.next <;> rw [e] at h p <;> first | contradiction |
      cases e' : j.raw.pick g ^^ f <;> rw [e'] at h <;> contradiction
  | @again r n j g d a f t =>
    unfold stopped Two.step at h
    rw [t] at h;contradiction
  | sink => contradiction
  | @stop r j d a =>
    have := a.space.long
    refine ⟨Choice.time 0 d-8,?_⟩
    rw [← run_add,a.alarm,j.raw.empty _ a.exactSize.symm]
    exact ⟨by unfold Choice.time distance;omega,rfl⟩

private theorem small (a : Ready r n j g d) {t : Nat} (l : t<8) :
    ¬detector.fires (run (board r n d) t) := by
  rw [a.alarm]
  have := a.space.long
  unfold Choice.time distance
  omega

theorem View.step (v : View q z) (h : ¬stopped program q) :
    ∃ t : Nat, 0<t ∧ t≤1035 ∧ View (Two.step program q) (run z t) ∧
      ∀ i<t, ¬detector.fires (run z i) := by
  cases v with
  | @start r n j g d a =>
    have e := a.exactSize
    cases j with
    | pair x y => exact ⟨5,by decide,by decide,.compare a,fun _ l => small a (by omega)⟩
    | send k u =>
      change n=2*k+u+1 at e;subst n
      cases k with
      | zero =>
        rw [moved];exact ⟨4,by decide,by decide,.branch a,fun _ l => small a (by omega)⟩
      | succ k =>
        refine ⟨524,by decide,by decide,?_,fun _ l => a.early (by omega)⟩
        cases g <;> exact RelayScale.pay a rfl
    | scale k u =>
      change n=k at e;subst n
      cases k with
      | zero => rw [ended];exact ⟨8,by decide,by decide,RelayScale.done a,fun _ => small a⟩
      | succ k =>
        refine ⟨524,by decide,by decide,?_,fun _ l => a.early (by omega)⟩
        cases g <;> exact RelayScale.pay a rfl
  | @compare r n x y g d a =>
    have e : n=max (up x y) (up y x) := a.exactSize
    unfold up at e
    cases n with
    | zero =>
      obtain ⟨rfl,rfl⟩ : x=0 ∧ y=0 := by omega
      rw [terminal]
      refine ⟨3,by decide,by decide,?_,?_⟩
      · rw [← run_add];exact RelayScale.done a
      intro i l;rw [← run_add];exact small a (by omega)
    | succ n =>
      by_cases b : x=0 ∨ y=0
      · rw [unpaired _ _ _ (by omega) b]
        refine ⟨519,by decide,by decide,?_,?_⟩
        · rw [← run_add]
          exact RelayScale.pay a (by cases x <;> cases y <;> first | rfl | omega)
        intro i l;rw [← run_add];exact a.early (by omega)
      obtain ⟨x,rfl⟩ : ∃ k, x=k+1 := ⟨x-1,by omega⟩
      obtain ⟨y,rfl⟩ : ∃ k, y=k+1 := ⟨y-1,by omega⟩
      rw [ordinary]
      refine ⟨1035,by decide,by decide,?_,?_⟩
      · rw [← run_add,show 5+1035=1040 by decide,Choice.turn]
        have u := a.next
        rw [Task.lower _ (by rw [← a.exactSize];omega)] at u
        exact View.start u
      intro i l;rw [← run_add];exact a.early (by omega)
  | @branch r n q g d a =>
    cases g
    · refine ⟨520,by decide,by decide,?_,?_⟩
      · rw [← run_add];exact RelayScale.pay a rfl
      intro i l;rw [← run_add];exact a.early (by omega)
    refine ⟨1,by decide,by decide,?_,?_⟩
    · rw [← run_add];exact View.take a
    intro i l;rw [← run_add];exact a.early (by omega)
  | take a =>
    refine ⟨519,by decide,by decide,?_,?_⟩
    · rw [← run_add];exact RelayScale.pay a rfl
    intro i l;rw [← run_add];exact a.early (by omega)
  | @pay r n j g d a p f =>
    by_cases e : (j.next.pending (j.raw.pick g ^^ f)).pc=.twice
    · exact ⟨1,by decide,by decide,.again a f e,fun _ l => a.safePay f _ (by omega)⟩
    rw [j.next.paid _ p e]
    exact ⟨516,by decide,by decide,afterPay a f,a.safePay f⟩
  | @again r n j g d a f t =>
    rw [j.next.shift _ t]
    refine ⟨515,by decide,by decide,?_,?_⟩
    · rw [← run_add];exact afterPay a f
    intro i l;rw [← run_add];exact a.safePay f _ (by omega)
  | stop _ => exact False.elim (h rfl)
  | sink a =>
    refine ⟨1,by decide,by decide,View.sink ?_,fun i _ p => a ⟨i,p⟩⟩
    rintro ⟨t,e⟩;rw [← run_add] at e;exact a ⟨_,e⟩

def simulation : Realizes program detector where
  Rel := View
  finish := finish
  advance v h := by
    obtain ⟨t,l,_,w,u⟩ := v.step h
    exact ⟨t,l,w,u⟩

end Rule30.Two.RelayScale
