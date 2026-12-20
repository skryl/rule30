import Rule30.TrackSpoolForecastFinish

/-! Every halting computation writes the same leading compressed
letter at some positive controller step. -/
namespace Rule30.TrackSpool.Forecast
open DoubleRelay.Bobbin Weave Counter
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

abbrev Symbol := Small.Letter (Fin Universal.size)
def alphabet := Small.symbols Universal.size
def control := Small.machine Universal.program
def initial (x : Nat) := Small.input (Track.Fixed.start x)
def pinIndex := address alphabet finalLetter

theorem compactHead {x k : Nat} (h : 0<x) (e : Fits (finish x) k) (w : List Symbol)
    (d : w.map Small.expand=encode (finish x) k) : w[0]?=some finalLetter := by
  have q := finishHead h e
  rw [←d,List.getElem?_map] at q
  cases z : w[0]? with
  | none => rw [z] at q;contradiction
  | some y =>
    rw [z] at q
    have b := congrArg Small.shrink (Option.some.inj q)
    rw [Small.shrink_expand,Small.shrink_expand] at b
    exact congrArg some b

theorem leading {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))
    (h : Halts (Two.step p) (Two.stopped p) s) :
    ∃n,(iterateSource (Track.step control) (initial (Universal.number p s)) (n+1))[0]?=
      some finalLetter := by
  obtain ⟨x,n,l,r⟩ := terminal p s h
  let v := Universal.initial p s
  have pos : 0<n := by
    cases n with
    | zero =>
      have e := done x
      rw [←r] at e
      exact False.elim (Universal.active p s e)
    | succ => omega
  have valid := fits_compact v
  have active : ¬Two.stopped Universal.program v := Universal.active p s
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  obtain ⟨j,b,f,z⟩ := reach Universal.program (Two.step Universal.program v) (finish x)
    (level v+1) (nextFits _ _ _ valid) k r
  let t := duration Universal.program v (level v)+j
  have u : iterateSource (Track.step (controller Universal.program)) (compact v) t=
      encode (finish x) b := by
    rw [compact,Two.Quotient.compose,(instruction _ _ _ valid active).2,z]
  have q := compactHead l f _ ((Small.simulate Universal.program v t).trans u)
  have d : 0<t := by unfold t duration;split <;> omega
  obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt d)
  rw [e] at q
  exact ⟨m,q⟩

end Rule30.TrackSpool.Forecast
