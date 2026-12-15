import Rule30.DoubleTapePentRewriteWatch

/-!
Closed all-time recognition before and after an arbitrary intervention.
A single future opening protects up to 1212 m prior ticks. It suffices to
establish the next valid opening, irrespective of the altered interior.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite.Watch
set_option Elab.async false

def tail (p : Program) (i : Nat) : Program := fun n => p (i+n)
variable {p : Program} {m n k i t d : Nat} {q : Bool} {x : Row}

theorem fits.tail (h : fits m p) (i : Nat) : fits m (Watch.tail p i) :=
  ⟨fun n b => h.1 (i+n) b,fun n => h.2 (i+n)⟩

theorem tick (p : Program) (q : Bool) (i : Nat) :
    state p q (i+1)=active ((p i).next (state p q i)) := rfl

theorem Ready.later (a : Ready m p i x q) (v : valid p) (n : Nat) :
    Ready m p (i+n) (run x (clock m (tail p i) n)) (state (tail p i) q n) := by
  induction n with
  | zero => exact a
  | succ n ih =>
    rw [clock,run_add,tick]
    exact ih.step v

theorem Ready.hit (a : Ready m p i x q) : (alarm m).fires x ↔ q=false := by
  obtain ⟨r,b,rfl⟩ := a.here
  rw [alarm,b.hits]
  simp [high]

theorem Ready.interval (a : Ready m p i x q) (h : fits m p) (lt : t<period m p i) :
    (alarm m).fires (run x t) ↔ t=0 ∧ q=false := by
  obtain ⟨r,b,c⟩ := a.here
  obtain ⟨_,e,_⟩ := (a.step h.1).here
  rw [alarm,b.exact e (by unfold period wait;have := h.2 i;omega) lt,←c]
  simp [high]

theorem Ready.no_early (a : Ready m p i (run x d) q) (lim : d≤1212*m) (lt : t<d) :
    ¬(alarm m).fires (run x t) := by
  intro e
  obtain ⟨_,b,_⟩ := a.here
  rw [show d=t+(d-t) by omega,run_add] at b
  have z := (Three.Safe.hit.mp e).gap b (by omega)
  omega

theorem Ready.report (a : Ready m p i x q) (h : fits m p) (t : Nat) :
    (alarm m).fires (run x t) ↔
      ∃ n, t=clock m (tail p i) n ∧ state (tail p i) q n=false := by
  constructor
  · intro e
    have find (k : Nat) (le : t<clock m (tail p i) k) :
        ∃ n, t=clock m (tail p i) n ∧ state (tail p i) q n=false := by
      induction k with
      | zero => rw [clock] at le;omega
      | succ k ih =>
        by_cases early : t<clock m (tail p i) k
        · exact ih early
        rw [clock] at le
        have eq : period m (tail p i) k=period m p (i+k) := rfl
        rw [eq] at le
        have u := (a.later h.1 k).interval h (t:=t-clock m (tail p i) k) (by omega)
        rw [←run_add,show clock m (tail p i) k+(t-clock m (tail p i) k)=t by omega] at u
        obtain ⟨v,z⟩ := u.mp e
        exact ⟨k,by omega,z⟩
    have r := Watch.later m (tail p i) 0 (t+1)
    rw [Nat.zero_add,clock,Nat.zero_add] at r
    exact find (t+1) r
  rintro ⟨n,rfl,b⟩
  exact (a.later h.1 n).hit.mpr b

theorem report (h : fits m p) (q : Bool) (t : Nat) :
    (alarm m).fires (run (input m p q) t) ↔ ∃ i, t=clock m p i ∧ state p q i=false := by
  have e : tail p 0=p := by funext n;simp [tail]
  simpa only [e] using (start m p q).report h t

theorem resume (h : fits m p) (next : Ready m p i (run x d) q) (lim : d≤1212*m) (t : Nat) :
    (alarm m).fires (run x t) ↔
      ∃ n, t=d+clock m (tail p i) n ∧ state (tail p i) q n=false := by
  by_cases lt : t<d
  · exact iff_of_false (next.no_early lim lt) (by rintro ⟨_,e,_⟩;omega)
  have a := next.report h (t-d)
  rw [←run_add,Nat.add_sub_of_le (by omega : d≤t)] at a
  exact a.trans (exists_congr fun _ => and_congr_left' (by omega))

theorem open_again {s : State} (l : Down x (tape m p i)) (u : Mode x s) (b : s.val≤2) :
    Ready m p i x (active s) := ⟨l,_,small u b,high_trit s⟩

theorem changed (a : Ready m p i x q) (h : fits m p) (t : Nat) :
    let z := (p i).change (run x (wait m))
    let d := (p i).period-(p i).date
    let b := active ((p i).output (!((p i).digit ^^ q)))
    (alarm m).fires (run z t) ↔
      ∃ n, t=d+clock m (tail p (i+1)) n ∧ state (tail p (i+1)) b n=false := by
  have e := Pass.switched (p:=p i) a.launch.1 a.launch.2
  exact resume h (open_again e.lower e.phase (h.1 i _)) (by have := h.2 i;omega) t

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite.Watch
