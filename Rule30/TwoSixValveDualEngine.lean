import Rule30.TwoSixValveDualRead

/-!
Both live predicates travel in the digit stream. The header,
number of letters, sentinel and alarm keep their old layout.
-/
namespace Rule30.Two.Six.Valve.Dual
open Ray (Table)
open Ray.Field (Board Calibrated)
open Track (Machine Ready Listen Pass Output Prime)
open Log (Entry address)

variable {m : Nat}

def Dispatch (s : Board) (p : Table m) (u v : Machine m) :=
  ∃ z, Listen s u.port z ∧
    let q := branch s u z p
    ∃ b r, Pass s u.port (Grid.block p q.1) b ∧
      Flow s (Ray.ROM.length m) q.2 b (symbol 0) u.first u.digits r ∧
      v=⟨r,q.1,u.first+u.digits+(m+3),u.digits+1⟩

variable {s : Board} {p : Table m} {a : Entry m} {u v f : Machine m}

theorem Dispatch.unique (x : Dispatch s p u v) (y : Dispatch s p u f) : v=f := by
  obtain ⟨z,r,b,c,g,e,rfl⟩ := x
  obtain ⟨z',r',b',c',g',e',rfl⟩ := y
  rw [←r.unique r'] at g' e' ⊢
  rw [←Pass.unique g g'] at e'
  rw [Flow.unique e e']

theorem Encodes.step (h : Encodes s u a) (r : Head s) (p : Table m) :
    ∃ v, Dispatch s p u v ∧ Encodes s v (Finite.step p a) ∧
      Output s v (Grid.bit p (Finite.step p a).1) := by
  obtain ⟨w,g,y⟩ := h.record
  obtain ⟨z,l⟩ := h.listen
  let q := select a.1 (data a.2 0) (p a.1)
  obtain ⟨b,x,t⟩ := g.send (Grid.legal p q.1)
  obtain ⟨c,k,e⟩ := flow t r q.2 h.valid.2 (by decide : 0<6)
  let v : Machine m := ⟨c,q.1,u.first+u.digits+(m+3),u.digits+1⟩
  have j : v.first=(w++a.2.map symbol).length+(m+3) := by
    simp only [v,y,h.digits,List.length_append,List.length_map]
  refine ⟨v,?_,?_,Track.report p q.1 e j⟩
  · refine ⟨z,l,?_⟩
    rw [h.command p l]
    exact ⟨b,c,x,by rw [y,h.digits];exact k,rfl⟩
  refine ⟨h.valid.step p,rfl,?_,w++a.2.map symbol++Grid.block p q.1,e,?_⟩
  · simp only [v,Finite.step,Six.length,h.digits]
  simp only [j,List.length_append,Grid.size]

theorem initial (h : Calibrated s) (v : Log.valid a)
    (e : Prime s (Rail.key p (coded a)) (coded a) u) : Encodes s u a := by
  let w := Rail.key p (coded a)
  let o := Ray.ROM.length m
  let ds := Log.raw (coded a)
  have b := coded_valid v
  have g : Rail.key p (coded a)<+:w := List.prefix_rfl
  obtain ⟨y,k,t,l,x,f,d⟩ := e.loaded h
  have digits (j : Nat) (q : j≤ds.length) :
      Log.cell (s.after u.port.now) o j=ds[j]?.getD 7 := by
    have a' (i : Nat) (a : i<w.length) :
        (s.after u.port.now).read i=Rail.tape w i := by
      rw [Rail.tape,List.getElem?_eq_getElem a,t _ a];rfl
    have m' := Rail.span p (coded a)
    change w.length=o+3*(ds.length+1) at m'
    rw [←Rail.placed g b _ q]
    simp only [Rail.cell,Log.cell,Pilot.cell]
    unfold o at *
    rw [a' _ (by unfold address;omega),a' _ (by unfold address;omega),a' _ (by unfold address;omega)]
  have r : Log.Holds (s.after u.port.now) o ds := by
    refine ⟨h.after _,b.raw,?_,?_⟩
    · intro j q
      rw [digits j (by omega),List.getElem?_eq_getElem q];rfl
    rw [digits _ (Nat.le_refl _),List.getElem?_eq_none (Nat.le_refl _)];rfl
  have m' := Rail.span p (coded a)
  change w.length=o+3*(ds.length+1) at m'
  change u.port.width=w.length-3 at k
  have q := Log.nonempty (coded a)
  change 0<ds.length at q
  refine ⟨v,x,?_,Log.labels a.1,⟨y,by omega,?_,r,l⟩,by simpa [Log.labels,coded] using f⟩
  · simpa only [coded,List.length_map] using d
  change u.port.width=address o ds.length
  unfold address;omega

end Rule30.Two.Six.Valve.Dual
