import Rule30.TrackSpoolCrossSlots

/-!
One complete pass beyond independent control. The phase tap and all
three types of writes are raw cells of the same row. The observation
does not count prior zeros, run the source walker or inspect the input.
-/
namespace Rule30.TrackSpool.Cross
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Window
set_option Elab.async false
set_option maxHeartbeats 2800000

def tape (y : Row) (s : Nat) (z : Int) (r n : Nat) : Nat → Word
  | 0 => []
  | m+1 => sectionAt y s z r n ++ tape y s (lower z r) r n m

def phase (y : Row) (s : Nat) (z : Int) (r m : Nat) :=
  if m=0 then y (z+1+↑s) else y (tap z r m+↑s)

def read (y : Row) (s : Nat) (z : Int) (r n m : Nat) : Config :=
  ⟨Weave.slot (phase y s z r m),tape y s z r n m⟩

variable {x : Row} {s r n d e : Nat} {z : Int} {p : Bool} {bs : Word}

theorem content (h : Live x s z p r bs) (l : 288*n≤r) (a : 0<n) :
    tape (run x s) s z r n bs.length=Weave.input (Depth.scan n p bs).2 := by
  induction bs generalizing p z with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,tape,emit h l a,ih (pass h).1,Depth.scan]
    simp only [Lanes.text,Bool.false_eq_true,↓reduceIte,next,Weave.input,List.flatMap_append]

theorem origin (u : Front.East x z) (e : Nat) : raw x (time e) (z+1)=true := by
  rw [raw,Window.downstream u _ _ (by omega),Pulse.travel,Pulse.base]
  have := later e
  exact decide_eq_true (by omega)

theorem configuration (h : Live x (time e) z true r bs) (u : Front.East x z)
    (l : 288*n≤r) (a : 0<n) :
    read (run x (time e)) (time e) z r n bs.length=Weave.start table (Depth.scan n true bs) := by
  have q : phase (run x (time e)) (time e) z r bs.length=(Depth.scan n true bs).1 := by
    rw [phase]
    split
    · rename_i f
      rw [List.length_eq_zero_iff.mp f]
      exact origin u e
    exact last h (by intro v;simp [v] at *) n
  rw [read,q,content h l a]
  rfl

theorem advance (h : Live x (time e) z true r bs) (u : Front.East x z)
    (l : 288*Depth.maximum d≤r) :
    read (run x (time e)) (time e) z r (Depth.maximum d) bs.length=
      Code.epoch (Depth.source d bs) (2*d+4) := by
  rw [Depth.beyond]
  exact configuration h u l (Nat.two_pow_pos _)

theorem reached (u : Front.East x z) (f : Fits x z r bs)
    (l : 288*Depth.maximum d≤r) (a : pitch r*bs.length≤e) :
    read (run x (time e)) (time e) z r (Depth.maximum d) bs.length=
      iterateSource CTS.next (Depth.source d bs) (Code.elapsed (Depth.source d bs) (2*d+4)) := by
  rw [advance (activate u f a) u l,Code.source]

end Rule30.TrackSpool.Cross
