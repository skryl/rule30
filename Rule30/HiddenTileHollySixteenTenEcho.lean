import Rule30.HiddenTileHollySixteenTenRun
import Rule30.HiddenTileHollySixteenBeat

/-! One fixed site, with equality of the entire trace between pulses.
The receiver boundary, then the ordinary light cone, shield the
column all the way to the next stationary visit. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten
open Ruler (frame)
open Fir (view)

def sensor : Int := -749
def monitor (t : Nat) := 13263*t+1343

variable {x y v : Row} {i a : State} {n t : Nat}

theorem Launched.lower (g : Launched x n i y) (h : Launched v n a y)
    (l : t≤date n) : ∀j,j<rail n-2 → frame x t j=frame v t j := by
  induction t with
  | zero =>
    intro j e
    rw [Ruler.origin,Ruler.origin,g.2.1 _ (by unfold rail at e;omega),h.2.1 _ (by unfold rail at e;omega)]
  | succ t ih =>
    intro j e
    have eq (k : Int) (u : k<rail n) : frame x t k=frame v t k := by
      by_cases b : k<rail n-2
      · exact ih (by omega) k b
      rw [g.free.fence (by omega) (by omega) u,h.free.fence (by omega) (by omega) u]
    rw [Ruler.add,Ruler.add v,Rotor.tick,Rotor.tick,
      eq _ (by omega),eq _ (by omega),eq _ (by omega)]

theorem Launched.shared (g : Launched x n i y) (h : Launched v n a y)
    (l : t≤804) : ∀j,j<0 →
    frame (sample x n 1006) t j=frame (sample v n 1006) t j := by
  induction t with
  | zero =>
    intro j e
    rw [Ruler.origin,Ruler.origin,g.prepared _ (by omega),h.prepared _ (by omega)]
  | succ t ih =>
    intro j e
    have eq (k : Int) (u : k<2) :
        frame (sample x n 1006) t k=frame (sample v n 1006) t k := by
      by_cases b : k<0
      · exact ih (by omega) k b
      rw [←show (0:Int)+↑k.toNat=k by omega,g.set.pairs (by omega) _ (by omega),
          h.set.pairs (by omega) _ (by omega)]
    rw [Ruler.add,Ruler.add (sample v n 1006),Rotor.tick,Rotor.tick,
      eq _ (by omega),eq _ (by omega),eq _ (by omega)]

theorem Launched.same (g : Launched x 1070 i y) (h : Launched v 1070 a y)
    (l : t≤12610) (d : t≠690) : run x t (-103)=run v t (-103) := by
  by_cases b : rail 1070-2≤ -103-↑t
  · rw [g.free.hears b (by omega),h.free.hears b (by omega),
      if_neg (by omega),if_neg (by omega)]
  by_cases p : t≤date 1070
  · have e := g.lower h p (-103-↑t) (by omega)
    rwa [frame,frame,Int.sub_add_cancel] at e
  by_cases r : t≤date 1070+804
  · let k := t-date 1070
    let j := -103-↑t-(rail 1070-1006)
    have e := g.shared h (t:=k) (by unfold k;omega) j (by unfold j;unfold rail date at *;omega)
    rw [sample,sample,frameView,frameView,←Ruler.add,←Ruler.add,
      show date 1070+k=t by unfold k;omega,
      show rail 1070-↑(1006:Nat)+j= -103-↑t by unfold j;omega,
      frame,frame,Int.sub_add_cancel] at e
    exact e
  rw [show t=(1609+10*1070)+(t-(1609+10*1070)) by unfold date at *;omega,run_add,run_add v]
  apply light_cone
  intro w _ z
  have e := g.receive.1 (w-778) (by omega)
  have f := h.receive.1 (w-778) (by omega)
  have k := e.trans f.symm
  rw [port.actual,port.actual,view,view,show (↑(1070:Nat):Int)-292+(w-778)=w by omega] at k
  exact k

theorem marked (i : State) : key i=15 ↔ i=0 := by decide +revert +kernel

theorem Present.signal (g : Present x (turn y) i) :
    run x 1343 sensor=decide (i≠0) := by
  have e := g.launched.free.hears (j:= -103) (t:=690) (by unfold rail;omega) (by omega)
  rw [start,Fir.view_run,view,←run_add] at e
  change run x 1343 sensor=_ at e
  rw [e]
  exact (by decide +kernel : ∀j : State,
    (if (-103:Int)= -103 ∧ key j=15 ∧ (690:Nat)=690 then false
      else Rotor.Front.Pair.Compass.stock (75+690) (-103-↑(690:Nat)))=decide (j≠0)) i

theorem Present.other (g : Present x (turn y) i) (h : Present v (turn y) a)
    (l : t≤13263) (d : t≠1343) : run x t sensor=run v t sensor := by
  by_cases p : t<653
  · apply light_cone
    intro j _ r
    unfold sensor at r
    rw [g.base _ (by omega),h.base _ (by omega)]
  have e := g.launched.same h.launched (t:=t-653) (by omega) (by omega)
  rw [start,start,Fir.view_run,Fir.view_run,view,view,←run_add,←run_add,
      show 653+(t-653)=t by omega] at e
  exact e

theorem Present.repeatable (g : Present x supply i) (k : Nat) :
    Present (run x (period*k)) (turn supply) (position i k) :=
  ⟨(g.after k).base.trans installed,(g.after k).word⟩

theorem position.zero (i : State) (k : Nat) : position i k=0 ↔ i=0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [position,show arrive (position i k)=0 ↔ position i k=0 from injective _ 0,ih]

theorem Present.high (g : Present x supply i) (k : Nat) :
    run x (monitor k) sensor=decide (i≠0) := by
  rw [monitor,run_add]
  have e := (g.repeatable k).signal
  simpa only [period,ne_eq,position.zero] using e

theorem Present.trace (g : Present x supply i) (h : Present v supply a)
    (t : Nat) : run x t sensor≠run v t sensor ↔
      (∃k,t=monitor k) ∧ (i=0 ↔ a≠0) := by
  by_cases q : ∃k,t=monitor k
  · obtain ⟨k,rfl⟩ := q
    rw [g.high,h.high]
    have e : ∃u,monitor k=monitor u := ⟨k,rfl⟩
    by_cases p : i=0 <;> by_cases r : a=0 <;> simp [e,p,r]
  rw [iff_false_intro (not_and_of_not_left _ q),iff_false]
  intro ne;apply ne
  let k := t/period
  let u := t%period
  have e : t=period*k+u := (Nat.div_add_mod _ _).symm
  have d : u≠1343 := by intro b;apply q;exact ⟨k,by rw [e,b];rfl⟩
  rw [e,run_add,run_add v]
  exact (g.repeatable k).other (h.repeatable k) (by unfold u period;omega) d

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten
