import Rule30.TwoReachEastSwitch

/-!
Change one raw command, either in the preloaded stream or in the
running row. At an ordinary two-counter landmark, packet 4 then
continues unchanged. Packet 0 takes one of two outgoing branches,
selected by the independent data bit. The changed and unchanged
packet trajectories stay distinct after every later command.
-/
namespace Rule30.Two.Reach.East.Duplex
open Feedback.Five
open Feedback.Five.Serial (Input words)
open First.Dense (row tape drop)
open Recurrent (frame frame_add toggle)
open Switch (atSlot)

def entry (stop : Bool) : State := if stop then 0 else 4
def write (stop data : Bool) : State := if stop then (if data then 3 else 2) else 4
def alternate (a f : Input) (n : Nat) := Switch.flip (stream a f) (11*n)

theorem action (stop u : Bool) :
    eval (List.replicate 9 u) (act (!u) (entry stop))=write stop u := by
  decide +revert +kernel

theorem rest (a f : Input) (n : Nat) :
    words (drop (drop (stream a f) (11*n)) 1) 9=List.replicate 9 (a n) := by
  apply List.ext_getElem (by rw [First.Dense.words_length,List.length_replicate])
  intro j h _
  rw [First.Dense.words_length] at h
  unfold words
  rw [List.getElem_map,List.getElem_range,drop,drop,List.getElem_replicate,stream,
    if_pos (by omega),show (11*n+(1+j))/11=n by omega]

def continuation (a f : Input) (n : Nat) := drop (stream a f) (11*n+10)

theorem now (s : State) (a f : Input) (n : Nat) :
    run (row (alternate a f n) s) (429*n)=
      toggle (run (row (stream a f) s) (429*n)) (-198*(n:Int)-1) := by
  have h := Switch.physical (stream a f) s (11*n)
  rwa [First.Dense.edited,First.Dense.wire,show 39*(11*n)=429*n by omega,
      show -18*↑(11*n:Nat)= -198*(n:Int) by omega] at h

variable {s : State} {a f : Input} {n : Nat} {stop : Bool}

theorem branch (h : eval (words f n) s=entry stop) (a : Input) :
    Held (atSlot (alternate a f n) s (11*n+10)) (tape (continuation a f n))
      (write stop (a n)) := by
  have z := (First.Dense.visit (stream a f) s (11*n)).2
  rw [control,h] at z
  have b := First.Dense.intervene z 9
  have e : drop (drop (stream a f) (11*n)) (9+1)=continuation a f n := by
    funext j
    rw [continuation,drop,drop,drop,show 11*n+(9+1+j)=11*n+10+j by omega]
  rw [rest,show drop (stream a f) (11*n) 0=a n by rw [drop,Nat.add_zero,front],action,e] at b
  have v := Switch.exact (stream a f) s (11*n)
  unfold atSlot at v
  unfold alternate atSlot
  rw [Nat.mul_add,frame_add,v]
  exact b

theorem ordinary (h : eval (words f n) s=entry stop) (a : Input) :
    Held (atSlot (stream a f) s (11*n+10)) (tape (continuation a f n)) (entry stop) := by
  have z := (First.Dense.visit (stream a f) s (11*n+10)).2
  have p : words (drop (stream a f) (11*n)) 10=List.replicate 10 (a n) := by
    apply List.ext_getElem (by rw [First.Dense.words_length,List.length_replicate])
    intro i hi _
    rw [First.Dense.words_length] at hi
    unfold words
    rw [List.getElem_map,List.getElem_range,drop,List.getElem_replicate,stream,
      if_pos (by omega),show (11*n+i)/11=n by omega]
  have u : ∀ (q : State) (b : Bool), eval (List.replicate 10 b) q=q := by
    decide +kernel
  rw [First.Dense.words_join,p,compose,control,h,u] at z
  exact z

theorem persistent (h : eval (words f n) s=entry stop) (a : Input) (k : Nat) :
    (∀ i : Nat, i<8 →
      atSlot (alternate a f n) s (11*n+1+k) i=atSlot (stream a f) s (11*n+1+k) i) ↔
        stop=false := by
  rw [alternate,Switch.later,control,h,front]
  exact (show ∀ b u : Bool, act (!u) (entry b)=act u (entry b) ↔ b=false
    by decide +kernel) stop (a n)

theorem follow (h : eval (words f n) s=entry stop) (a : Input) (k : Nat) :
    Held (atSlot (alternate a f n) s (11*n+10+k))
      (tape (drop (continuation a f n) k))
      (eval (words (continuation a f n) k) (write stop (a n))) := by
  have z := First.Dense.advance (branch h a) k
  unfold atSlot
  rw [Nat.mul_add 3 (11*n+10),frame_add]
  exact z

end Rule30.Two.Reach.East.Duplex
