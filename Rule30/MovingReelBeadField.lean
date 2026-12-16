import Rule30.MovingReelBeadVerdict
import Rule30.CompassGrowthCounterRaceSelectPress

/-!
Generalize the selector race to a cut anywhere along the moving
line. A ready upper line and the independent lower front suffice.
No cells east of the live bit need to be prescribed at the cut.
-/
namespace Rule30.MovingReel.Bead
namespace Field
open Rotor.Front.Pair.Compass hiding clock
open Growth.Counter
open Line hiding periodic
open Line.Rates.Race
open Line.Rates.Race.Select
open Stop (detector)

structure Chart (x y t : Nat) (qs : List Pins) (s u : Row) : Prop where
  time : t+qs.length=clock y
  prior : t≤change (scale x)
  top : Ready u (number y) qs
  above : ∀k:Int,right (scale x)+↑t<k → s k=u k
  below : ∀k:Int,k≤17 → s k=run (lower (scale x)) t k

variable {x y t : Nat} {qs : List Pins} {s u : Row}

theorem later (h : Chart x y t qs s u) (d : Nat) {k : Int}
    (g : right (scale x)+↑t+↑d<k) :
    run s d k=run u d k :=
  light_cone (fun i l _=>h.above i (by omega))

theorem early (h : Chart x y t qs s u) {d : Nat} (g : t+d+14≤change (scale x)) :
    detector.fires (run s d) ↔ detector.fires (run u d) := by
  rw [Stop.fires,Stop.fires,Queue.Flare.lit,Queue.Flare.lit,
    later h d (by unfold right;omega),later h d (by unfold right;omega),
    later h d (by unfold right;omega),later h d (by unfold right;omega)]

theorem window (h : Chart x y t qs s u) :
    8*qs.length≤number y ∧ Line.arrival (number y) qs+t=due (scale y) := by
  have e := h.time
  unfold Line.arrival Stop.alarm number due scale
  unfold clock at *
  omega

theorem send (h : Chart x y t qs s u) (l : y≤x)
    (f : eval qs (value u (number y) qs)=false) :
    let d := due (scale y)-t
    detector.fires (run s d) ∧ ∀k<d,¬detector.fires (run s k) := by
  obtain ⟨r,e⟩ := window h
  have a := h.top.first r f
  rw [show Line.arrival (number y) qs=due (scale y)-t by omega] at a
  have p : t+(due (scale y)-t)+14≤change (scale x) := by unfold change due scale at *;omega
  exact ⟨(early h p).mpr a.1,fun k g q=>a.2 k g ((early h (by omega)).mp q)⟩

theorem wall (h : Chart x y t qs s u)
    (g : x<y ∨ eval qs (value u (number y) qs)=true) {d : Nat}
    (a : t+d≤change (scale x)) {k : Int} (l : k≤17) :
    run u d k=run ether (t+d) k := by
  have e := h.time
  by_cases b : d≤qs.length
  · have r := h.top.wall b
    rw [r _ (by unfold Stop.left Queue.Flare.gate number clock;unfold clock at e;omega),periodic]
    apply Queue.Flare.same
    unfold Stop.left Queue.Flare.gate number
    omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge b)
  obtain ⟨r,f⟩ := h.top.flow
  rw [run_add,←Nat.add_assoc,e]
  cases v : eval qs (value u (number y) qs)
  · have p := g.resolve_right (by rw [v];decide)
    exact approaching r.socket (f.trans v) m (by
      unfold clock due scale;unfold clock at e;unfold change scale at a;omega) l
  exact protectedTop r.socket (f.trans v) m l

theorem protectedLow (h : Chart x y t qs s u)
    (g : x<y ∨ eval qs (value u (number y) qs)=true) {d : Nat}
    (a : t+d≤change (scale x)) {k : Int} (l : k≤17) :
    run s d k=run (lower (scale x)) (t+d) k := by
  induction d generalizing k with
  | zero => exact h.below _ l
  | succ d ih =>
    by_cases w : right (scale x)+↑t+↑(d+1:Nat)<k
    · rw [later h _ w,wall h g a l,(under _).2 _ a _ (by omega)]
    have p : k≤11 := by unfold right at w;omega
    rw [run,Nat.add_succ,run,Rule30.step,Rule30.step,ih (by omega) (by omega),
      ih (by omega) (by omega),ih (by omega) (by omega)]

theorem denied (h : Chart x y t qs s u)
    (g : x<y ∨ eval qs (value u (number y) qs)=true) :
    ¬detector.eventually s := by
  let d := change (scale x)-t
  have e := h.prior
  have p : t+d=change (scale x) := by unfold d;omega
  have f (k : Int) (l : k≤13) : run s d k=stopRow k := by
    rw [protectedLow h g (by omega) (by omega),p,(under _).1]
  have a : Line.Rates.Beacon.Armed (run s d) 0 :=
    ⟨Stop.Wave.below Line.Rates.Race.high.live (fun k l=>f k (by change k<13 at l;omega)),
      (f _ (by decide)).trans Line.Rates.Race.high.held⟩
  rintro ⟨k,b⟩
  by_cases z : d≤k
  · exact a.quiet ⟨k-d,by rwa [←run_add,Nat.add_sub_of_le z]⟩
  by_cases c : t+k+14≤change (scale x)
  · have j := (early h c).mp b
    obtain ⟨w,v⟩ := window h
    cases r : eval qs (value u (number y) qs)
    · have q := g.resolve_right (by rw [r];decide)
      exact (h.top.first w r).2 _ (by unfold due scale at v;unfold change scale at c;omega) j
    exact h.top.quiet w r ⟨_,j⟩
  rw [Stop.fires,Queue.Flare.lit,protectedLow h g (by omega) (by decide),
    protectedLow h g (by omega) (by decide),protectedLow h g (by omega) (by decide),
    protectedLow h g (by omega) (by decide)] at b
  exact dark (scale x) (t:=t+k) (d:=d-k) (by omega) (by omega) b

theorem alarm (h : Chart x y t qs s u) :
    detector.eventually s ↔ y≤x ∧ eval qs (value u (number y) qs)=false := by
  constructor
  · intro z
    refine ⟨Nat.le_of_not_gt fun g=>denied h (.inl g) z,?_⟩
    cases r : eval qs (value u (number y) qs)
    · rfl
    exact (denied h (.inr r) z).elim
  exact fun ⟨l,f⟩=>⟨_,(send h l f).1⟩

end Field
end Rule30.MovingReel.Bead
