import Rule30.TrackSpoolDuoPathTag

/-! A nonvacuous intervention at a source-selected high.
This position is the unique high in the finite forecast mask for
the next Track command, hence it necessarily survives the thinnings.
Both instructions can be decrements. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Hit
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
set_option Elab.async false
set_option maxHeartbeats 250000

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))
    (u v : Twin.Bank) (x : Row) (z : Int)

def Witness :=
  let w := symbols s.pc u v
  let m := w.length
  let a := Twin.symbols n
  let c := Twin.controller p
  let f := observe p s.pc x z m u.length 1
  let g := image p s.pc x z m u.length
  let j := date p s.pc m 1+1
  let j' := date p s.pc m 2
  let next := Twin.advance p (Twin.load s.pc u v)
  g m=f ∧
  ∃t ts,Track.step c next=t::ts ∧
    let i := Strike.tagIndex a f t
    f[i]?=some true ∧ (g u.length)[i]?=some true ∧
    ∃r,HighAt p s.pc (tested p s) (left s.pc u) i r ∧
      let k := (header p s.pc (tested p s) w).length+r
      let y := replay p s.pc x z m k
      run x j (z-↑k+↑j)=true ∧
      (∀d,Quad.Cut.edit x j z k d≠run x j d ↔ d=z-↑k+↑j) ∧
      decision p s.pc z m u.length (run x j')=Pair.pairValue p s ∧
      decision p s.pc z m u.length y=Pair.changed (Pair.pairValue p s)

variable {p s u v x z}

theorem witness (d : Ready p s.pc x z (symbols s.pc u v)) (a : Twin.Fit s u)
    (b : Twin.Fit s v) (l : ¬Two.stopped p s) (h : ¬Two.stopped p (Two.step p s)) :
    Witness p s u v x z := by
  have e := result p s d a b l h
  have front := e.2.2.2.1
  have state := e.2.2.2.2.2.1
  have safe := (Twin.simulation p _ _ state).1 0 (Twin.occupied state)
  have live := fun k => h ((terminal p _ state).mp k)
  obtain ⟨t,ts,f,k⟩ := Forecast.nextBit (Twin.symbols n) (Twin.controller p)
    (Twin.nonempty p) safe front live
  have hi := (k (Forecast.address (Twin.symbols n) t) ((Twin.symbols n).inside _)).mpr rfl
  obtain ⟨first,part,rest⟩ := seen d a l h
  refine ⟨first,t,ts,f,hi,?_⟩
  let m := (symbols s.pc u v).length
  let y := observe p s.pc x z m u.length 1
  let i := Strike.tagIndex (Twin.symbols n) y t
  let g := image p s.pc x z m u.length u.length
  have bound : i<g.length := by
    unfold g
    rw [part]
    exact Nat.lt_of_lt_of_le (short _ _ t (Twin.nonempty p) safe front)
      (wide p s.pc (tested p s) (nonempty s a))
  have j : g[i]?=some true := by
    obtain ⟨r,eq⟩ := rest
    have q : y=g++r := eq.symm
    have d₀ : y[i]?=some true := hi
    rwa [q,List.getElem?_append_left bound] at d₀
  exact ⟨j,causal d a l h j⟩

end Rule30.TrackSpool.Duo.Twins.Path.Hit
