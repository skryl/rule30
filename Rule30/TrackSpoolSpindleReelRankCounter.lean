import Rule30.TrackSpoolSpindleReelRankCommand

/-!
Specialize the two-command grid to the small two-counter compiler.
Every initial letter doubles. When the chosen counter is nonzero,
the new check array has no broadcast flag. This is the case used
by the fixed universal source.
-/
namespace Rule30.TrackSpool.Spindle.Reel.Rank.Counter
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Weave
open Weave.Counter
set_option maxHeartbeats 4500000
set_option maxRecDepth 3600

variable {Q : Type} (p : Program Q) (s : Two.Config Q)

theorem quietCheck (nz : Weave.Counter.chosen (order p s.pc) s≠0)
    (i : Nat) (v : Small.Letter Q) (h : Small.expand v=Weave.Counter.checked s (level s+1) i) :
    quiet (Small.machine p) v := by
  have g := firstFlag p s (level s+1) i (room s _ (fits_compact s))
  rw [decide_eq_false nz,Bool.and_false] at g
  change Weave.Counter.kind p (Small.expand v)=.broadcast ∧
    Weave.Counter.flag p (Small.expand v)=false
  rw [h]
  exact ⟨rfl,g⟩

theorem doubling (live : ¬Two.stopped p s) (nz : Weave.Counter.chosen (order p s.pc) s≠0) :
    ∀x∈Small.input s,Rank.Good (Small.machine p) x := by
  intro x h
  have l : (Small.machine p).kind x=.localStep := by
    have e : Track.Ready (Small.machine p) (Small.input s) :=
      (Small.correct p s).1 0 (Small.present s)
    rw [e.2.1 x h,Small.shape,Small.start,compact,encode,pack,Index.kind_array _ _ _ (positive _)]
    change (if stopping p s.pc then Track.Kind.halt else .localStep)=_
    rw [if_neg (fun u => live ((halting _ _).mp u))]
  have a := List.mem_map_of_mem (f:=Small.expand) h
  rw [Small.start,compact,encode,pack,Index.array] at a
  obtain ⟨i,_,d⟩ := List.mem_map.mp a
  have f := Small.lift p false x
  rw [←d,controller] at f
  change ((Small.machine p).output false x).map Small.expand=
    if stopping p s.pc then [] else double (origin s (level s) i) at f
  rw [if_neg (fun u => live ((halting _ _).mp u)),growing _ _ _ (fits_compact s)] at f
  generalize e : (Small.machine p).output false x=v at f
  refine ⟨l,?_⟩
  rw [e]
  cases v with
  | nil => simp at f
  | cons a v =>
    cases v with
    | nil => simp at f
    | cons b v =>
      simp only [List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at f
      exact ⟨a,b,by rw [f.2.2],quietCheck p s nz _ a f.1,quietCheck p s nz _ b f.2.1⟩

variable {r : Nat} (d : Program (Fin r)) (z : Two.Config (Fin r))

theorem two (live : ¬Two.stopped d z) (nz : Weave.Counter.chosen (order d z.pc) z≠0) :
    let a := Small.symbols r
    let c := Small.machine d
    let w := Small.input z
    let n := scale a
    let S := CTS.initial (Track.Binary.source d) (Track.Binary.input d z)
    (∀i,i≤limit n n → result a c w i=iterateSource CTS.next S (Code.elapsed S i)) ∧
    represents a c (Track.step c w) (result a c w (cost n)) ∧
    represents a c (Track.step c (Track.step c w)) (result a c w (limit n n)) :=
  commands _ _ (Small.nonempty d) (Small.present z) (doubling d z live nz)

end Rule30.TrackSpool.Spindle.Reel.Rank.Counter
