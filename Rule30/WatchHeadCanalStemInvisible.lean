import Rule30.WatchHeadCanalStemClock
import Rule30.WatchHeadCanalStemPair

/-! Same program shape, one different raw bit. That bit and
every resulting discrepancy move east forever. No fixed
stationary detector can separate the family, even if it may
fire as early as it likes. The table lengths are unbounded. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stem
open Ruler (frame)

namespace Base
variable (b : Base) (p m : Nat)

def pin := b.c.d+↑(2*p+5:Nat)

theorem both : Match (b.row p) (b.row (p+1)) b.c.d :=
  ⟨fun i h => ((b.agree p).west i h).trans ((b.agree (p+1)).west i h).symm,
    (b.agree p).left,(b.agree (p+1)).left⟩

theorem trail (t : Nat) (i : Int) (l : i<b.pin p-2+↑t) :
    run (b.row p) t i=run (b.row (p+1)) t i := by
  by_cases a : i≤b.c.d+1+↑t
  · exact (b.both p).atSite _ _ a
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=b.c.d+↑j+↑t := ⟨(i-b.c.d-↑t).toNat,by omega⟩
  unfold pin at l
  change frame (b.row p) t _=frame (b.row (p+1)) t _
  unfold row
  rw [(fresh _ _ p).cycle,(fresh _ _ (p+1)).cycle]
  simp [field,show j<2*p+3 by omega,show j<2*(p+1)+3 by omega,
    show j≠2*p+3 by omega,show j≠2*(p+1)+3 by omega]

theorem atTick :
    run (b.row (p+1)) 1=flip (run (b.row p) 1) (b.pin p+1) ∧
    run (b.row p) 1 (b.pin p+1)=false := by
  constructor
  · funext i
    by_cases l : i<b.pin p-2+↑(1:Nat)
    · rw [flip,trial,if_neg (by omega),(b.trail p _ _ l)]
    unfold pin at *
    obtain ⟨j,rfl⟩ : ∃ j : Nat, i=b.c.d+↑j+1 := ⟨(i-b.c.d-1).toNat,by omega⟩
    rw [flip,trial,b.atRead,b.atRead,b.atRead]
    split
    · rename_i h
      have : j=2*p+5 := by omega
      subst j
      simp [field]
      omega
    rename_i h
    apply Bool.eq_iff_iff.mpr
    simp [field,show j≠0 by omega,Bool.toNat]
    omega
  rw [pin,b.atRead]
  simp [field]

theorem trace (d : Detector) (h : d.start+↑d.pattern.length≤b.pin p-2) (t : Nat) :
    d.fires (run (b.row p) t) ↔ d.fires (run (b.row (p+1)) t) := by
  apply forall_congr'
  intro j
  rw [b.trail p t _ (by omega)]

theorem loadedPair (u : Bool) :
    (b.clock (p+u.toNat)).Loaded (prog p (stretch m u)) := by
  rw [asData]
  exact b.loaded ..

variable (a : Bool)

def Test (u : Bool) (j : Nat) :=
  (b.clock (p+u.toNat)).RawReport [0,2*p+1,4*m+5,0] 3 j 0

theorem recognized (e : b.c.E=launch 0 [a,false,true]) (u : Bool) (j : Nat) :
    b.Test p m u j ↔
      (goal p (stretch m u)).marked (current p (stretch m u) a false true j) := by
  let c := b.clock (p+u.toNat)
  have q := c.rawMarkedStep (p:=goal p (stretch m u)) (b.loadedPair p m u)
    (c.start (p:=prog p (stretch m u)) (w:=[a,false,true]) e) j
  change _ ↔ c.RawReport (Fast.shape (prog p (stretch m u))) 3 j 0 at q
  rw [commonShape] at q
  exact q.symm

theorem contrast (e : b.c.E=launch 0 [a,false,true]) :
    (∀ j, ¬b.Test p m false j) ∧ b.Test p m true (date m) ∧
    (∀ j<date m, ¬b.Test p m true j) := by
  refine ⟨fun j h => (exhausted p m a).2 ⟨j,(b.recognized p m a e false j).mp h⟩,
    (b.recognized p m a e true _).mpr (late p m a).1,?_⟩
  intro j l h
  exact (late p m a).2 _ l ((b.recognized p m a e true j).mp h)

theorem failed (e : b.c.E=launch 0 [a,false,true]) (d : Detector)
    (h : d.start+↑d.pattern.length≤b.pin p-2) :
    ¬∀ u, d.eventually (b.row (p+u.toNat)) ↔ ∃ j,b.Test p m u j := by
  intro q
  obtain ⟨f,g,_⟩ := b.contrast p m a e
  have z := (q true).mpr ⟨date m,g⟩
  obtain ⟨t,w⟩ := z
  obtain ⟨j,r⟩ := (q false).mp ⟨t,(b.trace p d h t).mpr w⟩
  exact f j r

theorem impossible (e : b.c.E=launch 0 [a,false,true]) (d : Detector) (bound : Nat) :
    ∃ n>bound, ¬∀ u, d.eventually (b.row (n+u.toNat)) ↔ ∃ j,b.Test n n u j := by
  let n := bound+d.pattern.length+(d.start-b.c.d).toNat+1
  refine ⟨n,by unfold n;omega,b.failed n n a e d ?_⟩
  unfold n pin
  omega

end Base
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stem
