import Rule30.TrackPairReadShiftTriple

/-! Justify full window replays for nonnegative reset residues,
including the six inverse ticks before each opening and all taps
through the sixteen ticks after the closing signal. -/
namespace Rule30.TrackPairRead.Shift
open Rotor.Front.Pair.Compass
open Queue (panel body)
open Pulse (Word)
open TrackFlag.Walk
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2100000

variable {p : CTS.Program} {w : Word} {e d : Nat}

def zone (e : Nat) := TrackFlag.Walk.ray e-6

theorem resetRow (g : valid p e)
    (a : body w+1+delay (plan p e) (written p (plan p e))=height (plan p e).length+d) :
    ∀i,zone e≤i → frame ((Queue.code p).row w) (date p e) i=
      frame (panel p).e.seed ((panel p).P*d+1) i := by
  intro i l
  have h := equation g w
  have b : TrackFlag.Walk.index p w e=d+2^(exponent e)*3 := by
    unfold cycle at h
    omega
  have k := Serial.deep (panel p) (exponent e)
  have r : (panel p).source=(-2:Int) := rfl
  have z : (panel p).tap (exponent e)<i := by
    unfold exponent at k ⊢
    unfold zone TrackFlag.Walk.ray depth duration at l
    omega
  rw [snapshot,b,(panel p).periodic d _ _ i z,(panel p).fromSeed]

def same (x y : Row) (r : Int) := ∀i,r≤i → x i=y i

theorem forward {x y : Row} {r : Int} (h : same x y r) (k : Nat) :
    same (frame x k) (frame y k) r := by
  induction k with
  | zero => rw [Ruler.origin,Ruler.origin];exact h
  | succ k ih =>
    intro i l
    rw [TrackFlag.Walk.update,TrackFlag.Walk.update,ih i l,ih (i+1) (by omega),
      ih (i+2) (by omega)]

theorem undo {x y : Row} {r z : Int} {k : Nat} (a : ∀i,z<i → x i=false)
    (b : ∀i,z<i → y i=false) (h : same (frame x k) (frame y k) r) : same x y r := by
  induction k with
  | zero => rwa [Ruler.origin,Ruler.origin] at h
  | succ k ih =>
    apply ih
    apply TrackFlag.Walk.previous (k:=z)
    · rw [←Ruler.add];exact h
    intro i l
    exact ((Pulse.dark a k).2 _ l).trans ((Pulse.dark b k).2 _ l).symm

theorem earlier (g : valid p e)
    (a : body w+1+delay (plan p e) (written p (plan p e))=height (plan p e).length+d)
    {y : Row} (b : ∀i,Queue.stop p<i → y i=false)
    (c : same (frame y 6) (frame (panel p).e.seed ((panel p).P*d+1)) (zone e)) :
    same (frame ((Queue.code p).row w) (date p e-6)) y (zone e) := by
  have h := TrackFlag.Walk.age p e
  apply undo (k:=6) _ b
  · rw [←Ruler.add,Nat.sub_add_cancel (by omega : 6≤date p e)]
    intro i l
    exact (resetRow g a i l).trans (c i l).symm
  rw [Queue.encoded]
  exact (Pulse.dark (j:=Queue.stop p) (fun i l => Queue.outside p w i (.inr l)) _).2

theorem full {y : Row} (h : same (frame ((Queue.code p).row w) (date p e-6)) y (zone e))
    (j : Nat) (b : j≤duration e+22) (i : Int) (l : 0≤i) :
    let t := date p e-6+j
    run ((Queue.code p).row w) t (address p t+i)=
      frame y j (address p t-↑t+i) := by
  let t := date p e-6+j
  have a := TrackFlag.Walk.window p e
  have z : epoch p t=e :=
    (within p e t).mpr ⟨.inr (by unfold t;omega),by unfold t;unfold finish at a;omega⟩
  have f : zone e≤address p t-↑t+i := by
    rw [addressCorrect,path,level,z]
    unfold zone TrackFlag.Walk.ray amount depth duration
    repeat' split
    all_goals omega
  have r := forward h j _ f
  rw [←Ruler.add,frame,show address p t-↑t+i+↑(date p e-6+j)=address p t+i by unfold t;omega] at r
  exact r

end Rule30.TrackPairRead.Shift
