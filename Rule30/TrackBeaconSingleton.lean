import Rule30.TrackBeaconCatch
import Rule30.TrackBeaconTwo

/-! Exact deadlines of the three short packets on the eight-phase
compiled source. A choice of any one stage is complete. The reader
still uses Visit to know when to inspect the moving sites. -/
namespace Rule30.TrackBeacon.Stage
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Ruler (frame)
set_option Elab.async false

variable {P w Q : Word} {k t n : Nat}

theorem multiple (h : Approaches P w) (b : 0<P.length) (v : Valid P w k)
    (e : queue P w k=[]) : k%8=0 := by
  obtain ⟨j,r⟩ := (h ⟨k,e⟩).last10 b
  have d := (h.ten b j).mp r
  have l : j+10≤k := (d k).mp e
  have f : queue P w (j+10)=[] := (d _).mpr (Nat.le_refl _)
  have y : k=j+10 := by
    by_cases a : j+10<k
    · exact False.elim (v _ a f)
    omega
  have a : queue P w j=(Stage.pulse).tape := congrArg CTS.Config.tape r
  have c := (Stage.pulse.identified (P:=P) (w:=w) (k:=j) (by
    intro _
    rw [a]
    decide)).mpr r
  have u : j%8=6 := c.1
  omega

variable (a : Stage)

theorem exactAt {q : Clock} (h : Approaches P w) (b : 0<P.length)
    (v : Visit q (board q P w) k t Q n) :
    a.fire q (frame (board q P w) t) k=true ↔ Ends (boundary P w) (k+a.lead) := by
  obtain ⟨r,_,_,e,_⟩ := launch v
  have f : k%8=a.phase → 0<(queue P w k).length := by
    intro p
    rw [List.length_pos_iff]
    intro g
    have z := multiple h b r g
    cases a <;> rw [phase] at p <;> omega
  obtain ⟨c,d⟩ := geometry r
  rw [e,a.see q c d f,a.identified f,a.endTime h b]

def Notice (a : Stage) (q : Clock) (x : Row) :=
  ∃k t Q n,Visit q x k t Q n ∧ a.fire q (frame x t) k=true

theorem found (b : 0<P.length) (d : Drain P w) : ∃j,
    iterateSource CTS.next (boundary P w) j=a.state P := by
  cases a with
  | warning => exact d.warning b
  | closing => exact d.last20 b
  | pulse => exact d.last10 b

theorem notice (q : Clock) (h : Approaches P w) (b : 0<P.length) :
    a.Notice q (board q P w) ↔ Weave.Stops (machine P).compile (false,w) := by
  constructor
  · rintro ⟨k,t,Q,n,v,z⟩
    exact ((a.exactAt h b v).mp z).terminal
  intro t
  obtain ⟨k,g⟩ := a.found b (h t)
  have e := (a.endTime h b k).mp g
  have f : Valid P w k := by
    intro j hj d
    have := (e j).mp d
    omega
  obtain ⟨u,n,v⟩ := reaches (q:=q) f
  exact ⟨k,u,P,n,v,(a.exactAt h b v).mpr e⟩

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem binary (q : Clock) :
    a.Notice q (board q (Binary.payload p) (Binary.word p s)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (a.notice q (Binary.approaches p s) ((Weave.Counter.Small.symbols m).program_pos _)).trans
    (Binary.correct p s)

theorem twin (q : Clock) :
    a.Notice q (board q (Twin.payload p) (Twin.word p s)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (a.notice q (Twin.approaches p s) ((Twin.symbols m).program_pos _)).trans (Twin.correct p s)

theorem fixed :
    a.Notice clock (install p s) ↔ Halts (Two.step p) (Two.stopped p) s :=
  (a.twin Universal.program (Universal.initial p s) clock).trans (Universal.fixed p s)

end Rule30.TrackBeacon.Stage
