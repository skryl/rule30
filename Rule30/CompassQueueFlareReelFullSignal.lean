import Rule30.CompassQueueFlareReelFullShield

/-! Two physical alarms on the same orbit. The first horizontal 000 at sites 1 through 3 is followed one tick later by the first completed vertical 00 at site 2. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Full

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

def detector : Detector := ⟨1,[false,false,false],by decide⟩
def fired (v : Word) (t : Nat) := detector.fires (run (layout v) t)
def report (n : Nat) := 49+572*width n

variable {v : Word} {n i j t : Nat} {x : Row}

theorem triggered (h : ¬running v) :
    Mill.Socket.load (reservoir v) (width v.length) false true false=layout v := by
  have z := open_field h
  have a := (Mill.Socket.independent (reservoir v) (width v.length) false false false).1
  rw [z.unchanged,show Mill.Socket.lhs (width v.length) false=edge v.length by
    unfold Mill.Socket.lhs Mill.Socket.off Mill.base edge;simp;omega] at a
  rw [show true=(!false) by rfl,a]
  funext y
  rw [layout,Copy.flip]
  split
  · subst y
    rw [z _ (by unfold edge Mill.base;omega),same (j:=64) (by unfold edge Mill.base;omega)]
    decide
  rfl

theorem sounded (h : ¬running v) : Hit (trace (layout v) 2) (due v.length) := by
  have a := (open_field h).alarm (z:=false) (a:=true) (b:=false) (c:=false) rfl
  rw [Mill.Socket.direct,triggered h] at a
  exact a

theorem panel (x : Row) : detector.fires x ↔ x 1=false ∧ x 2=false ∧ x 3=false := by
  constructor
  · intro h
    exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩⟩
  rintro ⟨a,b,c⟩ ⟨i,l⟩
  change i<3 at l
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
  · exact a
  · exact b
  exact c

theorem follows (h : fired v t) : double (trace (layout v) 2) (t+1) := by
  obtain ⟨a,b,c⟩ := (panel _).mp h
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.add_sub_cancel];exact b
  rw [trace,run,Rule30.step,show (2:Int)-1=1 by decide,show (2:Int)+1=3 by decide,a,b,c]
  rfl

theorem received (h : ¬running v) : fired v (report v.length) := by
  let k := width v.length
  have e := (open_field h).flight (z:=false) (a:=true) (b:=false) (c:=false) rfl (16+572*k)
  rw [Mill.Socket.change,if_neg (by decide),triggered h,←run_add,
    show 15+(18+(16+572*k))=report v.length by unfold report k;omega,
    Wave,show center (Flare.site (22*width v.length)) (16+572*k)=1 by
      unfold center Flare.site k;omega,show (16+572*k)%26=16 by omega] at e
  have table : ∀i : Fin 32,(flight 16).testBit i.val=true →
      i.val.testBit 0=false ∧ i.val.testBit 1=false ∧ i.val.testBit 2=false := by decide +kernel
  have p := table ⟨word (run (layout v) (report v.length)) 1 5,short ..⟩ e.2
  dsimp only at p
  rw [word_bit _ _ (show 0<5 by decide),word_bit _ _ (show 1<5 by decide),
    word_bit _ _ (show 2<5 by decide)] at p
  exact (panel _).mpr p

theorem answers (h : fired v t) : ¬running v ∧ report v.length≤t := by
  have g : ¬running v := fun e => (quiet e).absent _ (follows h)
  refine ⟨g,Nat.le_of_not_gt (fun d => ?_)⟩
  exact (sounded g).first.2 (t+1) (by unfold report at d;unfold due date;omega) (follows h)

theorem intrinsic (v : Word) :
    (∃t,double (trace (code.row v) 2) t) ↔ Halts CTS.next CTS.halted (origin v) := by
  rw [encoded,halts]
  constructor
  · rintro ⟨t,h⟩ g
    exact (quiet g).absent t h
  exact fun h => ⟨_,(sounded h).first.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Full
