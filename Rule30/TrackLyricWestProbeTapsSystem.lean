import Rule30.TrackLyricWestProbeTapsClip

/-! A single live machine. The two startup flags are consulted
only before the first tag. Thereafter a tick receives exactly the
two raw bits, with the finite internal drive furnishing every cue. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple.Pipe
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1600

inductive System (p : CTS.Program) where
  | idle (bank : Ferry.Chain) (d : Line p)
  | prime (bank : Ferry.Chain) (d : Line p)
  | wait (bank : Ferry.Chain) (d : Drive p)
  | sample (bank : Ferry.Chain) (d : Drive p)
  | off

def contact (v : Ferry.Chain) : Pair :=
  ((v 0).core.now.echo .anchor,(v 0).core.now.first.wave.1)

variable {p : CTS.Program}

def tick (z : Pair) (start tag : Bool) : System p → System p
  | .idle b d => if start then .prime (Ferry.startAt b) d else .idle b d
  | .prime b d =>
    let y := Ferry.move (some ⟨z,tag⟩) b
    if tag then .wait y (boot d) else .prime y d
  | .wait b d =>
    let v := Ferry.move none b
    let r := spin d (contact v) (v 0).live
    if lit (v 0).core.now then .off
    else if emit r false then .sample (Ferry.startAt v) r else .wait v r
  | .sample b d =>
    let r := spin d blank false
    let last := emit r true
    let y := Ferry.move (some ⟨z,last⟩) b
    if last then .wait y (boot r.tiles) else .sample y r
  | .off => .off

def firstStart (p : CTS.Program) (N : Nat) := firstDate p N-interval p N 1
def process (b : Ferry.Chain) (d : Line p) (f : Nat → Pair) (N : Nat) : Nat → System p
  | 0 => .idle b d
  | t+1 => tick (f (t+1)) (decide (t+1=firstStart p N)) (decide (t+1=firstDate p N))
      (process b d f N t)
def atTag (b : Ferry.Chain) (d : Line p) (f : Nat → Pair) (N T D : Nat) :=
  ∃v u,process b d f N T=.wait (Ferry.flow v (feed f T D) D D) (boot u)
def ring (b : Ferry.Chain) (d : Line p) (f : Nat → Pair) (N t : Nat) :=
  0<t ∧ process b d f N (t-1)≠.off ∧ process b d f N t=.off

variable {b : Ferry.Chain} {d : Line p} {f : Nat → Pair} {N T D t u : Nat}

theorem autonomous (z : Pair) (x y : Bool) (v : Ferry.Chain) (r : Drive p) :
    tick z x y (.wait v r)=tick z false false (.wait v r) ∧
    tick z x y (.sample v r)=tick z false false (.sample v r) := ⟨rfl,rfl⟩

theorem held (h : process b d f N t=.off) (l : t≤u) : process b d f N u=.off := by
  induction l with
  | refl => exact h
  | step _ ih => rw [process,ih];rfl

theorem once (h : ring b d f N t) (q : ring b d f N u) : t=u := by
  obtain ⟨_,m,g⟩ := h
  obtain ⟨_,n,r⟩ := q
  by_cases l : t<u
  · exact False.elim (n (held g (by omega)))
  by_cases k : u<t
  · exact False.elim (m (held r (by omega)))
  omega

theorem firstReset (b : Ferry.Chain) (d : Line p) (f : Nat → Pair)
    (h : 0<firstStart p N) :
    process b d f N (firstStart p N)=.prime (Ferry.startAt b) d := by
  have q (u : Nat) (l : u<firstStart p N) : process b d f N u=.idle b d := by
    induction u with
    | zero => rfl
    | succ u ih => rw [process,ih (by omega),tick,if_neg (mt decide_eq_true_iff.mp (by omega))]
  generalize e : firstStart p N=t
  cases t with
  | zero => omega
  | succ t => rw [process,q _ (by omega),tick,if_pos (decide_eq_true e.symm)]

theorem priming (b : Ferry.Chain) (d : Line p) (f : Nat → Pair)
    (l : D<T) (q : firstStart p N=T-D) (r : firstDate p N=T) (m : u<D) :
    process b d f N (T-D+u)=.prime (Ferry.flow b (feed f T D) D u) d := by
  induction u with
  | zero => rw [Nat.add_zero,←q,firstReset _ _ _ (by omega)];rfl
  | succ u ih =>
    rw [←Nat.add_assoc,process,ih (by omega),tick,decide_eq_false (by omega),
      if_neg (by decide),Ferry.flow,source,if_pos (by omega),decide_eq_false (by omega)]
    rfl

theorem primed (b : Ferry.Chain) (d : Line p) (f : Nat → Pair)
    (l : D<T) (z : 0<D) (q : firstStart p N=T-D) (r : firstDate p N=T) :
    atTag b d f N T D := by
  obtain ⟨u,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt z)
  have h := priming b d f l q r (show u<D by omega)
  have g : process b d f N T=tick (f T) (decide (T=firstStart p N))
      (decide (T=firstDate p N)) (process b d f N (T-D+u)) := by
    rw [show T-D+u=T-1 by omega]
    cases T with
    | zero => omega
    | succ t => rw [process,Nat.add_sub_cancel]
  refine ⟨b,d,?_⟩
  rw [g,h,tick,decide_eq_true r.symm,if_pos rfl]
  have y : Ferry.flow b (feed f T D) D D=
      Ferry.move (some ⟨f T,true⟩) (Ferry.flow b (feed f T D) D u) := by
    subst D
    rw [Ferry.flow,source,if_pos (by omega),decide_eq_true rfl,feed,
      show T-u.succ+u+1=T by omega]
  rw [y]

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple.Pipe
