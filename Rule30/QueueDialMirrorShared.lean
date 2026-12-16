import Rule30.QueueDialMirrorTaps

/-! A shared absolute phase, two identical width gauges and the same rule can reach opposite generated decisions with different termination outcomes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Mirror
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)

namespace Trial
variable (m : Bool)

def date := B 52+38912
def point := B 57+38912

theorem start : entry (input m) 2=22 ∧ target (input m) 2=27 := by
  rw [entry,target,target,(positions m).1,(positions m).2];decide

theorem info : stamp table (input m) 2=date ∧ skips (input m) 2=5 ∧
    front (input m) 2=1024 ∧ rear table (input m) 2=65536 := by
  obtain ⟨a,b⟩ := start m
  have z : pad table (input m)=30 := by cases m <;> decide
  have q : age table (input m) 2=38912 := by rw [age,hidden];cases m <;> decide
  rw [stamp,mark,a,z,skips,a,b,q,rear,generated,block,show 30+22=52 from rfl,date]
  exact ⟨rfl,rfl,by cases m <;> decide,by cases m <;> decide⟩

theorem chosen : Glide.next date 5=point ∧ Penta.Path.lag point=57 := by
  have h := info false
  have u := arrived table (input false) 2
  have z : pad table (input false)=30 := by decide
  have q : age table (input false) 2=38912 := by rw [age,hidden];decide
  rw [h.1,h.2.1,(start false).2,mark,q,z,block,show 30+27=57 from rfl,←point] at u
  have e : Glide.next date 5=point := u
  refine ⟨e,?_⟩
  have g := blockIndex table (input false) 2 27 (by decide)
  rw [mark,q,z,block,show 30+27=57 from rfl,←point] at g
  exact g

theorem contact :
    reached table (input m) 2 date 1024 65536 ∧
    test (stream table (input m)) date 1024 5 m ∧
    early (stream table (input m)) point 1024=(!m) ∧
    late (stream table (input m)) point 1024=m := by
  have g : flow table (input m) 2≠[] := by rw [generated];simp
  obtain ⟨a,b,c,d⟩ := info m
  have s := pair table (input m) 2 m [m] (generated m)
  dsimp only at s
  rw [a,b,c,chosen.1,chosen.2,show sky (-↑(57:Nat))=false by decide] at s
  refine ⟨(route table (input m) 2 _ _ _ (fun j l => Gauge.prior _ _ _ g j (by omega))).mpr
    ⟨a.symm,c.symm,d.symm⟩,?_,?_⟩
  · rw [←a,←c];exact (found table (input m) 2 m [m] (generated m) ..).mpr ⟨b.symm,rfl⟩
  simpa using s

theorem impossible :
    ¬∃f : Nat → Nat → Nat → Nat → Bool,∀m,
      let w := input m
      f (stamp table w 2) (front w 2) (rear table w 2) (skips w 2)=m := by
  rintro ⟨f,l⟩
  have g (m : Bool) : f date 1024 65536 5=m := by
    obtain ⟨a,b,c,d⟩ := info m
    rw [←a,←b,←c,←d];exact l m
  exact Bool.false_ne_true ((g false).symm.trans (g true))

theorem verdict :
    early (stream table (input m)) point 1024=true ↔ ∃n,flow table (input m) n=[] := by
  rw [(contact m).2.2.1,ending];cases m <;> decide

end Trial

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Mirror
