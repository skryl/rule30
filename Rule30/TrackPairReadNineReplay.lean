import Rule30.TrackPairReadNinePacked

/-! Physical replays and the same path on a plain right shift. -/
namespace Rule30.TrackPairRead.Nine
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open Single (span depth finish jump)
open TrackFlag.Walk (epoch date valid reaches edge)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {p : CTS.Program} {w : Word} {e d t : Nat}

theorem full (g : valid p e) (a : Single.Replay.agrees p w e d)
    {y : Row} (b : ∀i,Queue.stop p<i → y i=false)
    (c : Shift.same (frame y 4) (frame (panel p).e.seed ((panel p).P*d+1)) (Single.ray p e-3))
    (j : Nat) (l : j≤span p e+5) :
    let t := date p e-4+j
    sample p ((Queue.code p).row w) t=frame y j (address p t-↑t) := by
  let t := date p e-4+j
  have f : Single.ray p e-3≤address p t-↑t := by
    have z := room p e
    have u : t≤finish p e+1 := by unfold finish t;omega
    by_cases m : t=finish p e+1
    · rw [addressCorrect,m,last g]
      omega
    rw [addressCorrect,path,level,during (e:=e) (by unfold t;omega) (by omega),
      amount,extra,if_neg (by omega : ¬finish p e<t)]
    unfold Single.ray
    split <;> omega
  have r := Shift.forward (Single.Replay.earlier g a b c) j _ f
  rw [←Ruler.add,frame,show address p t-↑t+↑(date p e-4+j)=address p t by unfold t;omega] at r
  exact r

def passive (p : CTS.Program) (w : Word) (t : Nat) :=
  (Queue.code p).row w (address p t-↑t)

theorem gone (g : Shift.limit p w≤t) : passive p w t=false := by
  have h := (reaches p (Queue.stamp p w) t).mp g
  rw [passive,Queue.encoded,addressCorrect,path,level,amount,depth,span]
  apply Queue.outside _ _ _ (.inl _)
  unfold Queue.start
  omega

theorem quietShift (g : Shift.limit p w+2≤t) : Shift.hit table (passive p w) t=false := by
  rw [same]
  apply Bool.eq_false_iff.mpr
  intro a
  obtain ⟨_,⟨_,_,_,v,_⟩,_⟩ := (Reader.atTick ..).mp a
  rw [gone (by omega)] at v
  contradiction

theorem decideShift {m : Nat} (d : Shift.Machine Bool m) (p : CTS.Program) (w : Word) :
    Shift.asks d (passive p w) (Shift.limit p w)=true ↔ ∃t,Shift.hit d (passive p w) t=true :=
  Shift.answer d _ (a:=false) (fun _ => gone)

end Rule30.TrackPairRead.Nine
