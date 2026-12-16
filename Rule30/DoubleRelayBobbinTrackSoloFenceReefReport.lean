import Rule30.DoubleRelayBobbinTrackSoloFenceReefRun
import Rule30.DoubleRelayBobbinTrackSoloFenceReefBack

/-! One detector at the origin, fixed periodic western stock, and finite changes strictly east of the origin. The first deadline tests the actual generated ternary state. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

variable {x : Row} {n : Nat}

def endSite (n : Nat) : Int := 15*↑n+2

/-- A raw two-tick criterion. The bound for the first report is
a theorem about every earlier tick, not a new observer input. -/
def Decision (x : Row) (t : Nat) (v : Bool) :=
  (∀j<t,¬bell x j) ∧ (bell x t ↔ v=true)

theorem Base.exposed (h : Base x (endSite n)) : Port (run x 4) n := by
  intro i a
  rw [h.aperture (show i<endSite n from a)]
  unfold endSite
  exact cycle (by omega)

theorem transfer {t k : Nat} {v : Bool}
    (a : ∀i<t,¬bell x i) (h : Decision (run x t) k v) : Decision x (t+k) v := by
  have q (j : Nat) : bell x (t+j) ↔ bell (run x t) j := by
    rw [bell,bell,←run_add,←run_add,←Nat.add_assoc]
  refine ⟨?_,(q k).trans h.2⟩
  intro i l
  by_cases b : i<t
  · exact a i b
  rw [show i=t+(i-t) by omega,q]
  exact h.1 _ (by omega)

theorem Base.decision (h : Base x (endSite n)) (p : 0<n) :
    Decision x (30*n+5) (result x (endSite n)) := by
  have a := h.exposed.readout p
  change Decision (run x 4) (1+30*n) (run x 4 (endSite n)) at a
  rw [h.output] at a
  rw [show 30*n+5=4+(1+30*n) by omega]
  apply transfer _ a
  have k (t : Nat) (l : t≤4) : run x t 0=run stock t 0 := by
    rw [h.far (by unfold endSite;omega),evolution]
    unfold endSite
    exact cycle (by omega)
  intro j l z
  rw [bell,k _ (by omega),k _ (by omega)] at z
  exact quiet j z

namespace Script

variable {cs : List Cmd}

def start (n : Nat) (cs : List Cmd) := endSite n+drift cs
def enough (n : Nat) (cs : List Cmd) := 0<n ∧ 42*cs.length≤15*n
def date (n : Nat) (cs : List Cmd) := ticks cs+(30*n+5)

theorem Ready.last (h : Ready x (start n cs) cs) :
    Base (run x (ticks cs)) (endSite n) := by
  simpa only [start,Int.add_sub_cancel] using h.finish

private theorem finalField (h : Ready x (start n cs) cs) (t : Nat) (a : t≤ticks cs) :
    ∀i<endSite n,run (run x t) (ticks cs-t) i=stock (i+(-3*↑(ticks cs-t))+3*↑(ticks cs-t)) := by
  intro i l
  rw [←run_add,Nat.add_sub_of_le a,h.last i l]
  unfold endSite
  exact cycle (by omega)

private theorem recent {k : Nat} (w : ∀i<endSite n,run x k i=stock (i+(-3*↑k)+3*↑k))
    (e : 3∣k) : ∀i<endSite n-7*↑k,x i=stock (i+(-3*↑k)) :=
  by
    apply backGate (x:=x) (j:=endSite n) (t:=k) (-3*↑k)
    · intro i l
      rw [w i l]
    · unfold endSite;omega
    · exact e

private theorem after {k : Nat} (w : ∀i<endSite n,run x k i=stock (i+(-3*↑k)+3*↑k)) :
    ∀i<endSite n-7*↑k-3,x i=stock (i+(-3*↑k)) :=
  by
    apply back7 (x:=x) (j:=endSite n) (t:=k) (-3*↑k)
    intro i l
    rw [w i l]

/-- With the six-tick command count divisible by five, every
controller uses this same stock up to the displayed eastern cut. -/
theorem Ready.constant (h : Ready x (start n cs) cs) (a : 5∣cs.length)
    {i : Int} (l : i<endSite n-42*↑cs.length) : x i=stock i := by
  have w := finalField h 0 (by omega)
  have u := recent (x:=run x 0) (n:=n) (k:=ticks cs-0) w (by unfold ticks;omega) i (by unfold ticks;omega)
  exact u.trans (cycle (by unfold ticks;omega))

theorem Ready.precedes (h : Ready x (start n cs) cs) (z : enough n cs)
    (t : Nat) (l : t≤ticks cs) : run x t 0=stock (-3*↑(ticks cs-t)) := by
  have w := finalField h t l
  have y := z.2
  cases t with
  | zero =>
    simpa only [Int.zero_add] using recent (x:=run x 0) (n:=n) (k:=ticks cs-0) w (by unfold ticks;omega) 0 (by unfold endSite ticks;omega)
  | succ t =>
    simpa only [Int.zero_add] using after (x:=run x (t+1)) (n:=n) (k:=ticks cs-(t+1)) w 0
      (by unfold endSite ticks;unfold ticks at l;omega)

theorem Ready.quiet (h : Ready x (start n cs) cs) (z : enough n cs)
    (t : Nat) (l : t<ticks cs) : ¬bell x t := by
  have e (u : Nat) (k : u≤ticks cs) :
      run x u 0=tone (4*ticks cs+u) :=
    (h.precedes z u k).trans ((cycle (j:=3*↑(4*ticks cs+u)) (by omega)).trans (lit _))
  simp only [bell,e t (by omega),e (t+1) (by omega),tone,decide_eq_false_iff_not]
  omega

theorem Ready.observe (h : Ready x (start n cs) cs) (z : enough n cs) :
    Decision x (date n cs) (result (run x (ticks cs)) (endSite n)) :=
  transfer (h.quiet z) (h.last.decision z.1)

theorem Ready.hear {s : Token} (h : Ready x (start n cs) cs) (z : enough n cs)
    (u : Holds x (start n cs) s) :
    Decision x (date n cs) (bit (eval cs s)) := by
  rw [←h.value u]
  simpa only [start,Int.add_sub_cancel] using h.observe z

theorem Ready.hearMux (h : Ready x (start n (.select::cs)) (.select::cs))
    (z : enough n (.select::cs)) :
    Decision x (date n (.select::cs))
      (bit (eval cs (token (result x (start n (.select::cs)))))) := by
  rw [←h.sample]
  simpa only [start,Int.add_sub_cancel] using h.observe z

end Script

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
