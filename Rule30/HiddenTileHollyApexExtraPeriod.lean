import Rule30.HiddenTileHollyApexExtraAlarm

/-! Periodic exteriors and an optional diagnostic decoder. The
unclocked alarm uses neither this decoder nor any time counter. -/
namespace Rule30.TagRelay.Apex.Bank.Extra
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Birch (Returns)
open Fir (view)
set_option maxRecDepth 6500
set_option maxHeartbeats 4000000

private theorem tail (n i j : Nat) (a : 19≤i) (b : 19≤j) :
    Stream.take program i n=Stream.take program j n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    rw [Stream.take,Stream.take,ih (i+1) (j+1) (by omega) (by omega)]
    simp only [program,stable i a,stable j b]

theorem same : supply 20=supply 19 := by
  funext j
  unfold supply Stream.tape Stream.prefixRow
  rw [tail _ 20 19 (by decide) (by decide)]

theorem returns :
    Returns (view (Socket.base (chain 8) 0) (-1)) (arrival 19) period := by
  have h := visit (fun _ => false) 0 19
  have g := visit (fun _ => false) 0 20
  intro j l
  rw [Fir.view_run,Fir.view_run,view,view,show arrival 19+period=arrival 20 by rfl]
  exact (g.base _ (by omega)).trans ((congrFun same _).trans (h.base _ (by omega)).symm)

theorem encoding :
    ∃e : Encoding,∀v : Nibble,e.row (Socket.bits v)=board (fun _ => false) v := by
  obtain ⟨k,p,l,_,s⟩ := returns.exterior (by decide)
  refine ⟨Socket.install (chain 8) (k+1) p 1980 l,fun v => Socket.unfoldRow (by decide) l ?_ v⟩
  intro j
  have u := s j
  rw [view,view,show (-1:Int)+(-1-↑(k+j+p))= -1-↑(k+1+j+p) by omega,
    show (-1:Int)+(-1-↑(k+j))= -1-↑(k+1+j) by omega] at u
  exact u

theorem intrinsic :
    ∃e : Encoding,∀v : Nibble,
      let x := e.row (Socket.bits v)
      Bank.label (x 1954) (x 1955) (x 1958) (x 1961)=v ∧
      (∀t,alarm x t ↔ ∃k,t=arrival k+2109 ∧ atPop v (date k)=[]) ∧
      (∀n,(∃t,n≤t ∧ alarm x t) ↔ ∃i,atPop v i=[]) := by
  obtain ⟨e,h⟩ := encoding
  refine ⟨e,fun v => ?_⟩
  rw [h]
  exact ⟨Socket.identity _ _ _,rolling _ _,repeated _ _⟩

def physical (k : Nat) (x : Row) : Nibble :=
  ((List.finRange 16).find? (fun v => mark k v == phase (decode x))).getD 0

theorem readback (r : Row) (v : Nibble) (k : Nat) :
    physical k (run (board r v) (arrival k+663))=label v k := by
  have h := visit r v k
  have g : Ready (run (board r v) (arrival k))
      (Bridge.drive (scriptAt k) (supply (k+1))) (phase (value (mark k (label v k)))) := by
    rw [(inverse _).2]
    exact ⟨h.base.trans (Stream.installed program k),h.word⟩
  rw [run_add,physical,decoded (raw _ g),(inverse _).2]
  cases e : (List.finRange 16).find? (fun w => mark k w == mark k (label v k)) with
  | none =>
    have z := List.find?_eq_none.mp e (label v k) ((by decide +kernel : ∀i : Nibble,i ∈ List.finRange 16) _)
    simp at z
  | some w =>
    have z := List.find?_some e
    exact (markInjective k _ _).mp (eq_of_beq z)

theorem diagnostic (r : Row) (v : Nibble) (k : Nat) (l : k≤19) :
    tape (physical k (run (board r v) (arrival k+663))) k=atPop v (date k) := by
  rw [readback,(correct v k l).1]

end Rule30.TagRelay.Apex.Bank.Extra
