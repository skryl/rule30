import Rule30.DoubleRelayScaleRead

/-!
The same physical midpoint intervention as in Ferry, with the
surplus represented twice. After q further transfers the two legal
orbits enter one common DECJZ X instruction. The ensuing arithmetic
paths have different lengths in source instructions.
-/
namespace Rule30.Two.RelayScale
open Choice (board center distance)
open Choice.Index (tag)
open Ferry (payRow Matches Valid)
open Recurrent Feedback.Wall

def fork (x y : Nat) (g : Bool) (k : Nat) (f : Bool) :=
  Ferry.fork (up x y) (up y x) g k f

theorem justOne (x y : Nat) (g : Bool) (k : Nat) (f : Int) :
    fork x y g k true f≠fork x y g k false f ↔ f=center (slots x y-k) (padding x y)-168 :=
  Ferry.justOne _ _ _ _ _

def course (q i : Nat) : Task :=
  if i≤q then .send (q-i) (q+i) else .scale (3*q+1-i) (i-q-1)

theorem course_raw (q i : Nat) (h : i≤3*q+1) :
    (course q i).raw=Ferry.Job.send (3*q+1-i) (q+1+i) := by
  unfold course
  split <;> rw [Task.raw] <;> congr 1 <;> omega

private theorem begin (x y q : Nat) (g f : Bool) (p : 0<q) (h : max x y=min x y+2*q+1) :
    let k := min x y+q
    ∃ r, Ready r (3*q+1+1) (.send (q+1) (q-1)) (decide (y<x)) (padding x y) ∧
      fork x y g k f=payRow r (3*q+1) (padding x y) f := by
  let k := min x y+q
  have d := duration x y
  have e : slots x y-k=3*q+1+1 := by unfold k;omega
  have l : k≤slots x y := by omega
  obtain ⟨a,w⟩ := (Ferry.compiled (up x y) (up y x) g).path k l
  change Ferry.Ready _ (slots x y-k) _ _ _ at a
  change run (install x y g) (1040*k)=board _ (slots x y-k) (padding x y) at w
  rw [physical _ _ _ l,direction,phase,if_neg (by unfold k;omega),if_pos (by unfold k;omega),
    Choice.pointer,if_neg (by unfold k;omega),show max x y-k=q+1 by unfold k;omega,
    show k-min x y-1=q-1 by unfold k;omega,e] at a
  rw [e] at w
  refine ⟨_,a,?_⟩
  change (if f then toggle (run (install x y g) (1040*k+524))
    (center (slots x y-k) (padding x y)-168) else run (install x y g) (1040*k+524))=_
  simp only [run_add,w,e,payRow,Choice.edit,Choice.delay,Choice.site,if_true,
    Nat.mul_zero,Nat.zero_add,Nat.sub_zero,Int.sub_eq_add_neg]

variable {r : Row} {x y q d b : Nat} {g f : Bool}

private theorem nextRaw (a : Ready r (3*q+1+1) (.send (q+1) (q-1)) g d) (l : 0<q)
    (f : Bool) :
    Ferry.Ready (Choice.returned r false f) (3*q+1) (.send (3*q+1) (q+1)) (g ^^ f) d := by
  have v := a.feedback false f
  rw [Bool.xor_false,Task.raw,Ferry.Job.next,Ferry.Job.pick,
    show 2*(q+1)+(q-1)+1-1=3*q+1 by omega,show q-1+1=q by omega] at v
  exact v

/-- Every launch and every decoded row on both paths from the single
changed pay instruction. The bound b is any right support bound valid
through the final decision. -/
theorem path (x y q : Nat) (g f : Bool) (p : 0<q) (h : max x y=min x y+2*q+1)
    (b : Nat) (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let k := min x y+q
    let z := fork x y g k f
    let u := decide (y<x) ^^ f
    current z b=some ⟨.pay u,q,q⟩ ∧ View ⟨.pay u,q,q⟩ z ∧
    (∀ t : Nat, 0<t → t<516 → current (run z t) b=none) ∧
    (∀ i≤3*q+1, ∃ r, Ready r (3*q+1-i) (course q i) u (padding x y) ∧
      run z (516+1040*i)=board r (3*q+1-i) (padding x y) ∧
      ∀ t<1040, t≤1040*(3*q+1-i)+8 →
        current (run z (516+1040*i+t)) b=checkpoint (course q i) u t) ∧
    (∀ t, detector.fires (run z t) ↔ 1040*k+524+t=13*extent x y+4 ∧ u=false) := by
  let k := min x y+q
  have d := duration x y
  have e : slots x y-k=3*q+1+1 := by unfold k;omega
  obtain ⟨r,a,atZ⟩ := begin x y q g f p h
  have saved : Matches (up x y) (up y x) g (1040*k+524) (fork x y g k f) :=
    Ferry.matchesFork _ _ _ _ _
  change fork x y g k f=_ at atZ
  rw [atZ] at saved
  have c : Valid (up x y+up y x) k (Task.send (q+1) (q-1)).raw := by
    rw [total,Task.raw,Valid];unfold k;omega
  have m := payRead a c f
  have l : (Task.send (q+1) (q-1)).next=Task.send q q := by
    rw [Task.next,show q-1+1=q by omega]
  rw [l] at m
  dsimp only
  rw [atZ]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [observed saved (by decide) (by omega) (by omega),e,m.1]
    simp [onPay,Task.pays,Task.pending,Task.raw,Ferry.Job.pick]
  · have u := View.pay a (by rw [l];rfl) f
    rw [l] at u
    simpa [Task.pending,Task.raw,Ferry.Job.pick] using u
  · intro t lo hi
    have w := saved.advance t
    rw [Nat.add_assoc] at w
    rw [observed w (by omega) (by omega) (by omega),e]
    by_cases v : t=1
    · rw [v,show 524+1=525 by decide,m.2]
      simp [onAgain,Task.pending]
    simp [inspect,show 524+t≠524 by omega,show 524+t≠525 by omega,show 524+t≠8 by omega,
      show 524+t≠5 by omega,show 524+t≠4 by omega]
  · intro i li
    obtain ⟨v,w⟩ := (nextRaw a p f).transfer i li
    rw [← course_raw _ _ li] at v
    refine ⟨_,v,?_,?_⟩
    · rw [run_add,Ferry.resume,w]
    intro t lt tt
    have y0 := saved.advance (516+1040*i+t)
    rw [show 1040*k+524+(516+1040*i+t)=1040*(k+1+i)+t by omega] at y0
    rw [observed y0 lt (by omega) (by omega),show slots x y-(k+1+i)=3*q+1-i by omega,
      run_add,run_add,Ferry.resume,w]
    exact located v (by rw [total,course_raw _ _ li,Valid];unfold k;omega) t tt
  intro t
  rw [a.payAlarm f]
  apply and_congr _ Iff.rfl
  change 524+t=13*distance (3*q+1+1) (padding x y)+4 ↔ _=13*distance (slots x y) (padding x y)+4
  unfold distance;omega

end Rule30.Two.RelayScale
