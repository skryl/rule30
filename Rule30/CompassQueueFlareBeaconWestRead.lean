import Rule30.CompassQueueFlareBeaconWest

/-! One original clock reads each western installation.
At the marked launch a single-cell intervention at the live
head cancels every marked parse and silences the return forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon.West
open Center.Reverse (word)
open Ruler (frame)

variable (k m : Nat) (b : Bool)

def reader := mount b (highRay k m b) (wall k m b) (behind k m)

theorem loaded : (reader k m b).Loaded (program k) :=
  mountLoaded k b (highRay k m b) (wall k m b) (behind k m)

theorem inputTap : (reader k m b).tap 4=origin k m+11 :=
  mountOriginal b (highRay k m b) (wall k m b) (behind k m)

theorem headTap : (reader k m b).tap 10=origin k m :=
  mountGenerated b (highRay k m b) (wall k m b) (behind k m)

theorem stationAt : (reader k m b).tap 10+↑(ticks k)=pin k m := by
  rw [headTap,origin];omega

theorem observed : (∃ i,(reader k m b).RawReport [1,1,k,0] 3 i 0) ↔
    Prefix.alarm.eventually (launchRow k m b) := by
  rw [verdict,←source,←shapeEq]
  exact ((reader k m b).rawObserver (p:=target k) (loaded k m b) (w:=input b) rfl).symm

theorem firesAt : (reader k m true).Mark 4 3 ((reader k m true).row (count k true)) := by
  exact ⟨9,zeros k,rfl,((reader k m true).parsed (n:=count k true)
    (j:=9) (u:=true::zeros k) (age k true) ..).mpr ⟨rfl,rfl⟩⟩

theorem frameAt : (reader k m true).row (count k true)=
    fun i => field k m true (i+↑(ticks k)) := by
  funext i
  dsimp only
  rw [Fast.Clock.row,show (reader k m true).P=2 from rfl,scheduled,frame,
    show (reader k m true).x=launchRow k m true from rfl,arrival]

theorem head : (reader k m true).row (count k true) ((reader k m true).tap 10)=true := by
  rw [frameAt]
  dsimp only
  rw [stationAt,data]

def edit := Copy.flip (run (launchRow k m b) (ticks k)) (pin k m)

theorem changed : edit k m b (pin k m)=(!b) := by
  rw [edit,arrival,Copy.flip,if_pos rfl,data]

theorem unchanged (i : Int) (g : i≠pin k m) : edit k m b i=field k m b i := by
  rw [edit,arrival,Copy.flip,if_neg g]

theorem still : Relay.Ready (edit k m b) (station k m) := by
  constructor
  · intro i h
    rw [unchanged k m b i (Int.ne_of_lt h)]
    exact base k m b i h
  rw [←(ready k m b).2]
  have f (a : Int) (l : pin k m<a) (j : Nat) :
      word (edit k m b) a j=word (field k m b) a j := by
    induction j generalizing a with
    | zero => rfl
    | succ j ih => rw [word,word,unchanged _ _ _ _ (by omega),ih _ (by omega)]
  exact f _ (by unfold pin;omega) _

theorem toggle : rings (edit k m b) ↔ b=false := by
  rw [Relay.exact (still k m b) (by unfold station;omega)]
  change edit k m b (pin k m)=true ↔ _
  rw [changed,Bool.not_eq_true']

theorem veto : ¬(reader k m true).Mark 4 3 (fun i => edit k m true (i+↑(ticks k))) := by
  have r := Late.editedFrame (reader k m true) (count k true) 9
  rw [show (reader k m true).P=2 from rfl,scheduled,show 9+1=10 from rfl,stationAt] at r
  have e : (fun i => edit k m true (i+↑(ticks k)))=
      Late.damaged (reader k m true) (count k true) 9 := r
  rw [e]
  rintro ⟨j,u,_,p⟩
  exact Late.disarm (c:=reader k m true) (n:=count k true) (j:=9)
    (w:=zeros k) (age k true) j u p

theorem silence : ∀ t,¬Prefix.alarm.fires (run (edit k m true) t) :=
  fun t h => (by decide : true≠false) ((toggle k m true).mp ⟨t,(Prefix.fires _).mp h⟩)

theorem create : first (edit k m false) (15+26*station k m) :=
  Relay.send (still k m false) (by unfold station;omega) (changed k m false)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon.West
