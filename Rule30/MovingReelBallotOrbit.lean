import Rule30.MovingReelBallotTurns

/-!
The receiver can be installed at any false-half register, including
all intermediate halvings. There is still one board per installation.
-/
namespace Rule30.MovingReel.Ballot
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Coupler.Beacon (Safe cell advance next highOnly)
set_option maxRecDepth 7000
set_option maxHeartbeats 480000

variable {α : Type} (a : Alphabet α) (c : Controller α)
variable {w : List α} {u v : Word} {k : Nat}

def Receives (P u : Word) :=
  ∃k v,(machine P).state (false,u) k=(false,v) ∧ detector.eventually (launch a v)

theorem emptyDark (r : Nat) : ¬detector.eventually (startAt [] r) := by
  have q : stream [] r=[none] := by rw [stream,List.length_nil,Nat.log2_zero];rfl
  have f := reach 1 []
  have e : startAt [] r=seed (List.replicate 1 none++[]) := by rw [startAt,q];rfl
  rw [e]
  rintro ⟨t,h⟩
  rw [Rotor.Front.Pair.Compass.Growth.Counter.Stop.fires] at h
  by_cases l : t<143*1
  · exact f.2 _ l h
  rw [show t=143*1+(t-143*1) by omega,run_add,f.1] at h
  exact Gauge.safe _ h

theorem liveDark (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (r : a.Represents c w u) (f : Safe c w)
    (d : ¬Halts (DoubleRelay.Bobbin.Track.step c) (·=[]) w)
    (y : (machine (a.program c)).state (false,u) k=(false,v)) :
    ¬detector.eventually (launch a v) := by
  by_cases p : 0<v.length
  · obtain ⟨h,e⟩ := existsRank p
    obtain ⟨t,g,_⟩ := sweep (a.program c) e
    have q := highOnly a c ne r f d _ (advance y g)
    have m := received e g q
    exact fun z=>Bool.noConfusion (m.2.2.correct.mp z)
  rw [show v=[] from List.eq_nil_of_length_eq_zero (by omega)]
  exact emptyDark _

theorem accepts (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (r : a.Represents c w u) (f : Safe c w) :
    Receives a (a.program c) u ↔ Halts (DoubleRelay.Bobbin.Track.step c) (·=[]) w := by
  constructor
  · rintro ⟨j,x,y,z⟩
    exact Classical.byContradiction (fun d=>liveDark a c ne r f d y z)
  rintro ⟨n,g⟩
  induction n generalizing w u with
  | zero => exact False.elim (a.active c r g)
  | succ n ih =>
    obtain ⟨h,t,p⟩ := activation a c ne (w:=w) (f 0 (a.active c r)) r
    by_cases e : kind c w=.halt
    · exact ⟨0,_,rfl,p.alarm.correct.mpr e⟩
    obtain ⟨j,y,hj,vj⟩ := ih (next a c p.pass e) (fun i => f (i+1)) g
    exact ⟨h+2+j,y,by rw [Weave.Machine.advance,p.pass.finish,hj],vj⟩

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem twin :
    Receives (Twin.symbols m) (Twin.payload p) (Twin.word p s) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  obtain ⟨f,d⟩ := Twin.compact_correct p s
  exact (accepts _ _ (Twin.nonempty p) ((Twin.symbols m).represents _ (Twin.present s)) f).trans d

theorem fixed :
    Receives Coupler.Beacon.board Twin.Fixed.P (Coupler.Beacon.raw p s) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (twin Universal.program (Universal.initial p s)).trans (Universal.fixed p s)

end Rule30.MovingReel.Ballot
