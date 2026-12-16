import Rule30.CompassBellApertureSevenSoundPortRivetOctaveLive

/-! A flip of any generated control reverses the later
singleton. A flip of that singleton itself reverses the
outcome. All earlier rows stay literal in each experiment. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Octave
open Compass.Pulse (Word)

def edit (y : Row) (m i : Nat) := Pin.change y (place m i-2) (writeAt m i)
def veto (y : Row) (m : Nat) := Pin.change y (target m) (decideAt m)
def switch (w : Word) (i : Nat) := w.take i++(!(w[i]?.getD false))::w.drop (i+1)

variable {w u v : Word} {x : Row} {d : Bool} {i : Nat}

theorem toggled (u v : Word) (d : Bool) :
    Rail.odd (u++(!d)::v)=(!Rail.odd (u++d::v)) := by
  apply Bool.eq_iff_iff.mpr
  cases d <;> simp [Rail.odd,List.count_append,List.count_cons] <;> omega

theorem switched (l : i<w.length) :
    (switch w i).length=w.length ∧ Rail.odd (switch w i)=(!Rail.odd w) := by
  rw [switch,List.getElem?_eq_getElem l]
  simp only [Option.getD_some,List.length_append,List.length_take,List.length_cons,List.length_drop]
  refine ⟨by omega,?_⟩
  rw [toggled,←decompose l]

theorem transfer (l : i<w.length) :
    Sentry.flip (run (mount w x) (writeAt w.length i)) (place w.length i-2)=
      run (mount (switch w i) x) (writeAt w.length i) := by
  have a := Rail.reuse (frontOps w.length (w.take i)) (rest w.length (w.drop (i+1)))
    (Rail.toggle w[i]) 0 x false
  have g : switch w i=w.take i++(!w[i])::w.drop (i+1) := by
    rw [switch,List.getElem?_eq_getElem l];rfl
  have h := splitOps g
  rw [(switched l).1] at h
  have u : Rail.ticks (frontOps w.length (w.take i))=writeAt w.length i := by
    rw [Rail.ticks,frontOpsLength,List.length_take,Nat.min_eq_left (by omega)]
    unfold writeAt start;omega
  dsimp only at a
  rw [show Rail.change (Rail.toggle w[i]) false=Rail.toggle (!w[i]) from rfl,
    ←h,←splitOps (decompose l),u,(lengths w).2.1,frontOpsLength,List.length_take,
    Nat.min_eq_left (by omega),Rail.control,Bool.toNat_false,Int.natCast_zero,Int.add_zero] at a
  exact a

theorem sameVerdict {z : Row} {y : Nat → Row} {t n : Nat} {r : Bool}
    (h : Pin.Follows y z t n) (a : run z t (Pin.site t n)=r) : Pin.Verdict y t n r := by
  rw [←a];exact h.result

theorem response (g : x (origin w.length)=true) (l : i<w.length) :
    let y:=edit (mount w x) w.length i
    (∀t<writeAt w.length i,y t=run (mount w x) t) ∧
    y (decideAt w.length) (target w.length)=(!datum w) ∧
    Pin.Verdict y (submit w.length) 0 (!Rail.odd w) := by
  have a := (held g).1
  have v := switched l
  have e : x (origin (switch w i).length)=true := by rw [v.1,g]
  obtain ⟨b,r⟩ := held e
  have u := (late e).2.2.1
  rw [v.1] at b r u
  have k := (writeBefore l).2.2
  have f := wait w.length
  have z := Pin.splice a b (by omega) (transfer l).symm
  rw [v.2] at r
  unfold datum at u
  rw [v.2] at u
  refine ⟨fun _ h=>if_pos h,?_,sameVerdict z r⟩
  dsimp only
  rw [edit,Pin.change,if_neg (by omega),transfer l,←run_add,
    show writeAt w.length i+(decideAt w.length-writeAt w.length i)=decideAt w.length by omega]
  exact u

theorem decisive (g : x (origin w.length)=true) :
    let y:=veto (mount w x) w.length
    (∀t<decideAt w.length,y t=run (mount w x) t) ∧
    y (decideAt w.length) (target w.length)=(!datum w) ∧
    Pin.Verdict y (submit w.length) 0 (!Rail.odd w) := by
  have a := Rail.register 0 (through w) [Rail.toggle true] x
  have q := (late g).2.2.1
  unfold origin at g
  change Pin.Verdict (Pin.change (mount w x)
    (Rail.location (ops w).length 0 (through w).length) (Rail.ticks (through w)))
    (Rail.ticks (ops w)) 0 (Rail.evaluate [Rail.toggle true]
      (!Rail.evaluate (through w) (x (Rail.origin (ops w).length 0)))) at a
  rw [(lengths w).2.2.2,(lengths w).2.2.1,(lengths w).1,(lengths w).2.1,g,delivered,
    Rail.evaluate,Rail.evaluate,Rail.command] at a
  refine ⟨fun _ h=>if_pos h,?_,?_⟩
  · dsimp only
    rw [veto,Pin.change,if_neg (by omega),Nat.sub_self,run,Sentry.flip,Tower.trial,if_pos rfl,q]
  rw [show (true ^^ (!datum w))=(!Rail.odd w) by unfold datum;cases Rail.odd w <;> rfl] at a
  exact a

end Octave

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
