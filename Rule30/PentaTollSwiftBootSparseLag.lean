import Rule30.PentaTollSwiftBootSparseBounce

/-! For two successful inputs on one common patch the second
station must track the first with a lag of exactly two turns.
This includes every cell through the pickup on turn boundaries,
the ordered emissions and every subsequent alarm. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Reversing
open Solo.Bounce
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

variable {x y : Trace} {n j m : Nat} {w : List Bool}

theorem sync (h : Live x) (g : Live y) (a : phase x j=phase y m)
    (u : Valid x j w n) (v : Valid y m w n) (k : Nat) (l : k≤n) :
    phase x (j+k)=phase y (m+k) ∧ pending x j w k=pending y m w k := by
  induction k with
  | zero => exact ⟨a,rfl⟩
  | succ k ih =>
    obtain ⟨f,r⟩ := ih (by omega)
    have e := u k (by omega)
    rw [r,v k (by omega)] at e
    have t := (Option.some.inj e).symm
    constructor
    · rw [←Nat.add_assoc,←Nat.add_assoc,Solo.Bounce.next,Solo.Bounce.next,f,t]
    rw [pending,pending,r,h.output,g.output,f,t]

theorem lock (h : Live x) (g : Live y) (a : phase x j=phase y m)
    (u : Valid x j w n) (v : Valid y m w n) (k : Nat) (l : k<n) :
    phase x (j+k)=phase y (m+k) ∧ x.pickup (j+k)=y.pickup (m+k) ∧
      Solo.Bounce.send x (j+k)=Solo.Bounce.send y (m+k) ∧ x.zero (j+k)=y.zero (m+k) ∧ x.low (j+k)=y.low (m+k) := by
  obtain ⟨f,r⟩ := sync h g a u v k (by omega)
  have e := u k l
  rw [r,v k l] at e
  have t := (Option.some.inj e).symm
  refine ⟨f,t,?_⟩
  rw [h.output,g.output,(h _).2.2,(g _).2.2,(h _).1,(g _).1,f,t]
  exact ⟨rfl,rfl,rfl⟩

variable {s : List Nat}

def view (s : List Nat) (a : Bool) := traceOn true a (Counter.tail s)

theorem follow (g : check s n) (k : Nat) (l : k<n) :
    let x := view s true
    let y := view s false
    phase x (2+k)=phase y k ∧ x.pickup (2+k)=y.pickup k ∧ Solo.Bounce.send x (2+k)=Solo.Bounce.send y k ∧
      x.zero (2+k)=y.zero k ∧ x.low (2+k)=y.low k := by
  have f : Valid (view s true) 0 (Solo.Transfer.word 0 0) (n+2) := (test s n).mp g true
  have t : Valid (view s false) 0 (Solo.Transfer.word 1 0) n := (test s n).mp g false
  have h : Live (view s true) := Solo.Bounce.live true true _
  have d : Live (view s false) := Solo.Bounce.live true false _
  rw [Nat.add_comm n,split] at f
  obtain ⟨a,r,_⟩ := reverse h (initial _) f.1
  have b := f.2
  rw [r] at b
  have e := lock h d a b t k l
  simpa only [Nat.zero_add] using e

theorem lag (g : check s n) (k : Nat) (l : k<n) (i : Int) (r : i≤220) :
    run (install s true) (69537*(2+k)) i=run (install s false) (69537*k) i := by
  obtain ⟨a,b,_⟩ := follow g k l
  by_cases e : i=220
  · subst i
    have f := congrArg Bool.not b
    simp only [view,traceOn,observe,Solo.Bounce.input,if_true,Bool.not_not] at f
    exact f
  simp only [view,traceOn,Solo.Bounce.register] at a
  have t := (Solo.Bounce.station true).orbit true (Counter.tail s) (2+k)
  have u := (Solo.Bounce.station true).orbit false (Counter.tail s) k
  dsimp only at t u
  rw [install,install,Solo.Bounce.board,Solo.Bounce.board,t,u,a]
  simp only [Attach.board,if_pos (show i<220 by omega)]

theorem alarms (g : check s n) (k : Nat) (l : k+1<n) :
    Solo.Bounce.alarm (view s true) (2+k)=Solo.Bounce.alarm (view s false) k := by
  rw [Solo.Bounce.alarm,Solo.Bounce.alarm,Nat.add_assoc,(follow g k (by omega)).2.2.2.1,(follow g (k+1) l).2.2.2.2]

theorem shifted (h : law s) (t : Nat) :
    reportAt true (run (install s true) (139074+t)) ↔
      reportAt true (run (install s false) t) := by
  have a := report_iff true true (Counter.tail s) (139074+t)
  have b := report_iff true false (Counter.tail s) t
  dsimp only at a b
  rw [install,install,Solo.Bounce.board,Solo.Bounce.board,a,b]
  constructor
  · rintro ⟨j,l,g⟩
    let k := j-2
    have f := alarms ((criterion _).mpr h (k+2)) k (by omega)
    rw [show 2+k=j by unfold k;omega] at f
    exact ⟨k,by unfold k;omega,f.symm.trans g⟩
  rintro ⟨j,l,g⟩
  exact ⟨2+j,by omega,(alarms ((criterion _).mpr h (j+2)) j (by omega)).trans g⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Reversing
