import Rule30.LampStopQuintWakeMeetPort

/-!
Run any Boolean instruction on the two lower register bits after
a freely chosen number of cycles. At every later double visit its
answer is carried in the same physical slot. At a stationary port
a first 101 announces the answer with no scheduled start time.
-/
namespace Rule30.LampStop.Quint.Wake.Meet
open Grid.Revisit.ClockRail
open HiddenTile (Strip)
open Ruler (frame)
open HiddenTile.Restart (under realized)
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

variable {x y : Row} {b c : Bool} {i : Index} {m t r : Nat} {j : Int}
open Act (Op eval)

variable {g : Op} {k : Nat}

def shift (k : Nat) := (480:Int)+60*↑k
def place (k : Nat) (x : Row) : Row := fun j => x (j-shift k)
def duration (m : Nat) := date m+1440
def command (m k : Nat) (g : Op) (x : Row) := place k (load m (plate g) x)

theorem move (k : Nat) (x : Row) (t : Nat) : run (place k x) t=place k (run x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext j
    rw [run,ih,step,place,place,place,place,run,step,
      show j-1-shift k=j-shift k-1 by omega,show j+1-shift k=j-shift k+1 by omega]

theorem movePair (h : Pair x (-480) b c) (k : Nat) : Pair (place k x) (60*k) b c := by
  constructor
  · intro u j l
    rw [place,shift,show 60*↑k-60*(↑u+1)+↑j-(480+60*↑k)= -480-60*(↑u+1)+↑j by omega]
    exact h.1 u j l
  intro j l
  rw [place,shift,show 60*↑k+↑j-(480+60*↑k)= -480+(↑j:Int) by omega]
  exact h.2 j l

theorem result (h : Live x (start m) b i) (g : Op) :
    Pair (run (load m (plate g) x) (duration m)) (-480) (first g b) (second g b (lo i)) :=
  execute h ((by decide +kernel : ∀q,plate q<2^28) g) (table g b (lo i))

theorem toggle (h : Live x (start m) b i) :
    Pair (run (load m controlled x) (duration m)) (-480) b (b ^^ lo i) :=
  execute h (by decide) (control b (lo i))

theorem reads (h : Live x (start m) b i) (g : Op) (l : Nat) :
    run (load m (plate g) x) (duration m+180*l) (-407-60*l)=eval g b (lo i) := by
  have a := (result h g).visit (2*l)
  rw [show 90*(2*l)=180*l by omega,show (2*l)%2=0 by omega] at a
  have w := a.gate 9
  rw [show tap 9=73 by rfl,show (-480:Int)-30*↑(2*l:Nat)+↑(73:Nat)= -407-60*↑l by omega,
    ←run_add,show (0==1)=false by rfl,Bool.xor_false] at w
  exact w.trans (output g b (lo i))

theorem port (h : Live x (start m) b i) (g : Op) (l : 5*duration m+16≤60*k) :
    Ready (command m k g x) (duration m) k (first g b) (second g b (lo i)) := by
  refine ⟨?_,l,by unfold duration date;omega⟩
  rw [command,move]
  exact movePair (result h g) k

theorem read (h : Live x (start m) b i) (g : Op) (l : 5*duration m+16≤60*k) :
    Beat.Meter.First (command m k g x) (duration m+180*k+4) ∧
    run (command m k g x) (duration m+180*k+6) 64=eval g b (lo i) := by
  obtain ⟨a,e⟩ := (port h g l).read
  exact ⟨a,e.trans (output g b (lo i))⟩

end Rule30.LampStop.Quint.Wake.Meet
