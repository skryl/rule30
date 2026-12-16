import Rule30.MovingReelBloomTrack

/-!
To test a compiled eight-phase activation, send every enabled lane.
The input encoder uses no program size, controller lane, beacon
offset or output bits. The emitted thirteen-bit pattern denotes a
payload operation when the compiler uses a different program.
-/
namespace Rule30.MovingReel.Bloom
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track hiding sweep
open Coupler.Beacon (highOnly advance)
set_option maxRecDepth 7000
set_option maxHeartbeats 520000

variable {α : Type} (a : Alphabet α) (c : Controller α)
variable {w : List α} {u v : Word} {k h : Nat}

def Receives (P u : Word) :=
  ∃k v,(machine P).state (false,u) k=(false,v) ∧ detector.eventually (row v)

theorem activate (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (hw : DoubleRelay.Bobbin.Track.Ready c w) (r : a.Represents c w u) :
    ∃h v,Coupler.Beacon.Pass a c w u h v ∧ Sweep u h v ∧
      Tokens (a.program c) (image (odd v)) (Select (a.program c) u h) ∧
      Gauge.heard (row u) (11*h+(ticksOut (odd v)+163)) (kind c w=.halt) := by
  obtain ⟨h,v,f⟩ := Gauge.activate a c ne hw r
  obtain ⟨s,q⟩ := coded (Ballot.rankOf _ _ f.pass.height) f.pass.register
  rw [f.pass.finish] at q
  have m : (kind c w=.halt)=(true∉odd v) := propext
    (f.alarm.correct.symm.trans (Gauge.report (odd v)).correct)
  exact ⟨_,_,f.pass,s,q,by rw [m];exact s.alarm⟩

theorem liveDark (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (r : a.Represents c w u) (f : Coupler.Beacon.Safe c w)
    (d : ¬Halts (DoubleRelay.Bobbin.Track.step c) (·=[]) w)
    (y : (machine (a.program c)).state (false,u) k=(false,v)) :
    ¬detector.eventually (row v) := by
  by_cases p : 0<v.length
  · obtain ⟨h,e⟩ := Ballot.existsRank p
    obtain ⟨t,g,_⟩ := Ballot.sweep (a.program c) e
    have q := highOnly a c ne r f d _ (advance y g)
    have m : (odd t)[Coupler.Beacon.slot a]?=some true := by rw [odd,thin_tail];exact q
    exact fun z=>(sweep e g).alarm.correct.mp z (List.mem_of_getElem? m)
  rw [show v=[] from List.eq_nil_of_length_eq_zero (by omega)]
  exact emptyDark

theorem accepts (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (r : a.Represents c w u) (f : Coupler.Beacon.Safe c w) :
    Receives (a.program c) u ↔ Halts (DoubleRelay.Bobbin.Track.step c) (·=[]) w := by
  constructor
  · rintro ⟨j,x,y,z⟩
    exact Classical.byContradiction (fun d=>liveDark a c ne r f d y z)
  rintro ⟨n,g⟩
  induction n generalizing w u with
  | zero => exact False.elim (a.active c r g)
  | succ n ih =>
    obtain ⟨h,t,p,_,_,j⟩ := activate a c ne (w:=w) (f 0 (a.active c r)) r
    by_cases e : kind c w=.halt
    · exact ⟨0,_,rfl,j.correct.mpr e⟩
    obtain ⟨k,y,hk,vk⟩ := ih (Coupler.Beacon.next a c p e) (fun i => f (i+1)) g
    exact ⟨h+2+k,y,by rw [DoubleRelay.Bobbin.Weave.Machine.advance,p.finish,hk],vk⟩

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem twin :
    Receives (Twin.payload p) (Twin.word p s) ↔ Halts (Two.step p) (Two.stopped p) s := by
  obtain ⟨f,d⟩ := Twin.compact_correct p s
  exact (accepts _ _ (Twin.nonempty p) ((Twin.symbols m).represents _ (Twin.present s)) f).trans d

theorem fixed :
    Receives Twin.Fixed.P (Coupler.Beacon.raw p s) ↔ Halts (Two.step p) (Two.stopped p) s :=
  (twin Universal.program (Universal.initial p s)).trans (Universal.fixed p s)

end Rule30.MovingReel.Bloom
