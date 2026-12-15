import Rule30.WatchHeadCanalLaneIssue
import Rule30.WatchHeadCanalLaneSeal

/-! Three genuine early single-site interventions at the
minimum clock period. The western distance parameter is free. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane

/-- Intervene only once, as the indicated tap is read or written.
The resulting trajectory is the ordinary Rule 30 evolution. -/
def Removed (n r t : Nat) : Prop :=
  let x := live 0 n
  let site := x.tap r+↑t
  let y := run (board 0 n true) t
  let z := flip y site
  let d := 63810-t
  y site=true ∧ z site=false ∧
  run z d (station 0 n+13)=false ∧
  ¬x.Mark 2 1 (damage 0 n r t d) ∧
  ¬Watched.alarm.eventually z

variable (n : Nat)

private theorem transfer {r t : Nat}
    (h : run (board 0 n true) t ((live 0 n).tap r+↑t)=true)
    (q : run (edit 0 n r t) (63810-t) (station 0 n+13)=false ∧
      ¬(live 0 n).Mark 2 1 (damage 0 n r t (63810-t)))
    (s : ¬Watched.alarm.eventually (edit 0 n r t)) : Removed n r t := by
  refine ⟨h,?_,q.1,q.2,s⟩
  rw [flip,trial,if_pos rfl,h]
  rfl

private theorem positioned (m r k : Nat) (h : (live m n).row k ((live m n).tap r)=true) :
    run (board m n true) (P m*k) ((live m n).tap r+↑(P m*k))=true := h

theorem early :
    Watched.Control.First (live 0 n).x (8297001+129*n) ∧
    Removed n 1 0 ∧ Removed n 7 6930 ∧ Removed n 7 7362 := by
  have full := (first 0 n).1
  rw [show report 0 n=8297001+129*n by
    unfold report wait distance
    rw [show T 0=63810 from rfl]
    omega,←initial] at full
  refine ⟨full,transfer n ?_ ?_ (Slice.headSilence n),
    transfer n ?_ ?_ (Slice.birthSilence n),transfer n ?_ ?_ (Slice.parentSilence n)⟩
  · exact positioned n 0 1 0 (data 0 n).1
  · have q := removeOrigin 0 n
    rw [show T 0=63810-0 from rfl] at q
    exact q
  · exact positioned n 0 7 385 (receipt 0 n).2.2.1
  · have q := removeIssue 0 n
    rw [show issued 0=6930 from rfl,show remaining 0=63810-6930 from rfl] at q
    exact q
  · exact positioned n 0 7 409 (data 0 n).2.2.1
  · have q := removeParent 0 n
    rw [show parent 0=7362 from rfl,show lag 0=63810-7362 from rfl] at q
    exact q

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
