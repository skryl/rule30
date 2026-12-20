import Rule30.TrackSpoolDuoPathTokens

/-! The carry at the physical separator slot contains both
real branch tests. The high bit is computed from the retained
or duplicated cells, with the second PC selected by the first
test. No extra copy of either counter is required. -/
namespace Rule30.TrackSpool.Duo.Twins.Path
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open Quad (Q)
set_option Elab.async false
set_option maxHeartbeats 420000

variable {n : Nat} (p : Program (Fin n)) (q : Fin n) (g : Bool)

def fragment (a : Bool) (t : Twin.Token) :=
  let d := Twin.axis (p q)
  if Twin.mode (p q)=.prefix then [Twin.sift d (a ^^ Twin.hit d t) t] else Twin.duplicate d t

theorem tokenOutput (a lead : Bool) (t : Twin.Token) :
    cells (block p q g a (atom (.cell lead (.token q t)))).2=
      (fragment p q a t).map (.token (Pair.dest p q g)) := by
  have first : cells (pass p (prep p q) a [.cell lead (.token q t)])=
      (Twin.controller p).output (Track.signal (Twin.controller p)
        (lane (prep p q) a) (.token q t)) (.token q t) := by
    rw [pass,walk,walk,List.append_nil]
    exact cellsEmit _ _ _ _
  by_cases d : Twin.mode (p q)=.prefix
  · simp only [block,atom,if_pos d,release,cellsRelease,first,fragment]
    cases a <;> cases g <;> simp [Twin.controller,Twin.out,Twin.action,Track.signal,
      Twin.flag,prep,lane,d,releaseLetter,Pair.dest] <;> rfl
  simp only [block,atom,if_neg d,first,fragment]
  have j : Pair.dest p q g=Twin.dest q false (p q) := by
    unfold Pair.dest
    cases h : p q <;> rw [h] at d <;> first | rfl | contradiction
  simp [Twin.controller,Twin.out,d,j]

def stage (a : Bool) (u : Twin.Bank) :=
  let d := Twin.axis (p q)
  if Twin.mode (p q)=.prefix then Twin.halve d a u else Twin.twice d u

theorem finish (d b : Bool) (u v : Twin.Bank) :
    Twin.finishBit d b (u++v)=Twin.finishBit d (Twin.finishBit d b u) v := by
  induction u generalizing b with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,Twin.finishBit,Twin.finishBit,ih]

theorem stageCons (a : Bool) (t : Twin.Token) (u : Twin.Bank) :
    stage p q a (t::u)=fragment p q a t ++
      stage p q (a ^^ Twin.hit (Twin.axis (p q)) t) u := by
  simp only [stage,fragment]
  split
  · rfl
  rw [Twin.twice,List.flatMap_cons];rfl

theorem through (l : p q≠.halt) (m : p (Pair.dest p q g)≠.halt) (lead a h : Bool)
    (u : Twin.Bank) :
    let d := Twin.axis (p q)
    let k := Twin.axis (p (Pair.dest p q g))
    scan (gateAt p q g) ⟨a,h⟩ (Track.mark lead (u.map (Twin.Cell.token q)))=
      ⟨Twin.finishBit d a u,Twin.finishBit k h (stage p q a u)⟩ := by
  dsimp only
  induction u generalizing lead a h with
  | nil => unfold stage;split <;> rfl
  | cons t u ih =>
    rw [List.map_cons,LampStop.Bank.markHead,scan,advanceAt]
    have e : carry (Twin.controller p) a (atom (.cell lead (.token q t))).2=
        (a ^^ Twin.hit (Twin.axis (p q)) t) := by
      rw [atom]
      simp only [carry,tokenEvent p l]
    rw [e,once,carried p m (tokenOutput p q g a lead t),ih,Twin.finishBit,stageCons,finish]

variable (s : Two.Config (Fin n)) {u : Twin.Bank}

theorem entry (a : Twin.Fit s u) (l : ¬Two.stopped p s)
    (m : ¬Two.stopped p (Two.step p s)) :
    scan (gateAt p s.pc (tested p s)) zero (Track.mark true (u.map (Twin.Cell.token s.pc)))=
      Pair.pairValue p s := by
  have h : p (Pair.dest p s.pc (tested p s))≠.halt := by rw [Pair.chosen];exact m
  have f : Twin.Fit (Two.step p s) (stage p s.pc false u) := by
    rw [stage]
    rcases liveMode p (q:=s.pc) l with k|k
    · rw [if_neg (by rw [k];decide)]
      exact Twin.doubled a k
    rw [if_pos k]
    exact Twin.leftHalf a k
  rw [zero,through p _ _ l h,Pair.chosen,Twin.parity,Twin.parity,Twin.tested a,Twin.tested f,
    Bool.false_xor,Bool.false_xor]
  rfl

end Rule30.TrackSpool.Duo.Twins.Path
