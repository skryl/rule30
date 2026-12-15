import Rule30.CompassBellCrestFocusDial

/-!
A fixed radius-five scanner with no time or phase argument reports
the current marked bit throughout the entire command. At the
marked phase it is precisely the current head. Its own register
can be changed at any nonfinal tick, affecting the next reading.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series.Wire

def cell (x : Row) := site (stamp x)
def impose (x : Row) (z : Bool) := set x (stamp x) z

variable {s : CTS.Config model.prog} {x y : Row} {t : Nat}

theorem finite (x : Row) : 1≤cell x ∧ cell x≤5 := by
  have k : ∀ u : Nat,index u≤4 := by intro i;unfold index;split <;> decide
  have := k (stamp x)
  unfold cell site
  omega

theorem radius (h : ∀ i,-5≤i → i≤5 → x i=y i) :
    stamp x=stamp y ∧ cell x=cell y ∧ localBit x=localBit y := by
  have e : stamp x=stamp y := by
    rw [stamp,stamp,h _ (by decide) (by decide),h _ (by decide) (by decide),
      h _ (by decide) (by decide),h _ (by decide) (by decide),h _ (by decide) (by decide),
      h _ (by decide) (by decide)]
  have u := finite x
  refine ⟨e,congrArg site e,?_⟩
  rw [localBit,localBit,read,read,h (site (stamp x)) (show -5≤cell x by omega) u.2,e]

theorem single (x : Row) (z : Bool) (i : Int) (e : i≠cell x) : impose x z i=x i :=
  if_neg e

theorem diagnostic (p : sim.Rel s x) (v : Bool) (l : t<13) :
    localBit (run (probe x v) t)=v := by
  rw [localBit,phase p v l]
  exact stream p _ l

theorem nextReading (p : sim.Rel s x) (v z : Bool) (l : t<12) :
    localBit (Rule30.step (impose (run (probe x v) t) z))=z := by
  rw [localBit,impose,phase p v (by omega),phaseAfter p v z l]
  exact transfer p _ _ l

theorem current (p : sim.Rel s x) (l : t<13) :
    stamp (run x t)=t ∧ localBit (run x t)=(!x 4) := by
  have a := phase p (!x 4) l
  have b := diagnostic p (!x 4) l
  rw [original] at a b
  exact ⟨a,b⟩

theorem physical (p : sim.Rel s x) (q : s.phase=model.mark) (l : t<13) :
    s.tape.head?=some (localBit (run x t)) := by
  rw [(current p l).2]
  exact headNow p q

theorem reports (p : sim.Rel s x) (l : t<13) :
    localBit (run x t)=true ↔ model.marked s := by
  rw [(current p l).2,Bool.not_eq_true',markedNow p]

theorem actuates (p : sim.Rel s x) (z : Bool) (l : t<12) :
    localBit (Rule30.step (impose (run x t) z))=z := by
  have a := nextReading p (!x 4) z l
  rwa [original] at a

theorem travels (p : sim.Rel s x) (l : t<12) :
    cell (run x (t+1))=cell (run x t)+1 ∨ cell (run x t)=cell (run x (t+1))+1 := by
  have h := linked p false l
  rw [cell,cell,(current p (by omega)).1,(current p (by omega)).1]
  exact h.imp_right And.left

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series.Wire
