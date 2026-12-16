import Rule30.DoubleRelayBobbinTrackTwinLaw

/-! Every nonempty controller round is legal. Exhaustion is equivalent to halting of the ordinary two-counter program. The concrete decoder recovers the instruction label and both counts including after any successful instruction. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Twin
open Weave.Counter (Program Move Path Safe)
set_option Elab.async false

variable {Q : Type} {s : Two.Config Q} {w : List (Cell Q)}

def sample (p : Program Q) (w : List (Cell Q)) : Nat → List (Cell Q)
  | 0 => w
  | n+1 => advance p (sample p w n)

theorem occupied (e : Holds s w) : w≠[] := by
  obtain ⟨u,v,_,_,rfl⟩ := e
  exact active _ _ _

theorem simulation (p : Program Q) (s : Two.Config Q) (w : List (Cell Q)) (h : Holds s w) :
    Safe (controller p) w ∧
    (Halts (Track.step (controller p)) (·=[]) w ↔ Halts (Two.step p) (Two.stopped p) s) :=
  Weave.Counter.transfer p (controller p)
    (fun _ k => sample p w k) (fun c k => Holds c (sample p w k))
    (fun _ _ a => occupied a)
    (fun c k e => done p c (sample p w k) e)
    (fun c k e d => instruction p c (sample p w k) e d)
    s 0 h

theorem compact_correct (p : Program Q) (s : Two.Config Q) :
    Safe (controller p) (compact s) ∧
    (Halts (Track.step (controller p)) (·=[]) (compact s) ↔
      Halts (Two.step p) (Two.stopped p) s) :=
  simulation p s _ (loaded s)

def pc : Cell Q → Q
  | .token q _ | .held q _ | .seam q | .report q _ => q

def digit (d : Bool) : Cell Q → Bool
  | .token _ a => hit d a
  | _ => false

def magnitude (d : Bool) (w : List (Cell Q)) :=
  ((w.filter (digit d)).length/2).log2

def read (w : List (Cell Q)) : Option (Two.Config Q) :=
  w.head?.map fun a => ⟨pc a,magnitude true w,magnitude false w⟩

theorem reflects (h : Holds s w) (d : Bool) : magnitude d w=value s d := by
  obtain ⟨u,v,a,b,rfl⟩ := h
  have f (x : Bank) :
      ((x.map (Cell.token s.pc)).filter (digit d)).length=size d x := by
    induction x with
    | nil => rfl
    | cons z x ih =>
      rw [List.map_cons,List.filter_cons,size_cons,digit]
      cases hit d z <;> simp [ih]
  rw [magnitude,load,List.filter_append,List.filter_cons,show digit d (.seam s.pc)=false from rfl,
    if_neg (by decide),
    List.length_append,f,f,a d,b d,show (2^value s d+2^value s d)/2=2^value s d by omega,
    Nat.log2_two_pow]

theorem decode (h : Holds s w) : read w=some s := by
  rw [read,reflects h,reflects h]
  obtain ⟨u,v,_,_,rfl⟩ := h
  cases u <;> rfl

theorem read_compact (s : Two.Config Q) : read (compact s)=some s := decode (loaded s)

def duration (p : Program Q) (s : Two.Config Q) := if mode (p s.pc)=.prefix then 2 else 1

theorem short (p : Program Q) (s : Two.Config Q) :
    duration p s=1 ∨ duration p s=2 := by unfold duration;split <;> simp

theorem command (p : Program Q) (s : Two.Config Q) (w : List (Cell Q)) (h : Holds s w) :
    iterateSource (Track.step (controller p)) w (duration p s)=advance p w := by
  obtain ⟨u,v,_,_,rfl⟩ := h
  rw [advance,loadedKind,duration]
  split <;> rfl

theorem successor (p : Program Q) (s : Two.Config Q) (w : List (Cell Q))
    (h : Holds s w) (n : ¬Two.stopped p s) :
    read (iterateSource (Track.step (controller p)) w (duration p s))=some (Two.step p s) := by
  rw [command p s w h]
  exact decode (instruction p s w h n).1

end Rule30.DoubleRelay.Bobbin.Track.Twin
