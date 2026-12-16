import Rule30.QuickLibrarySteerSwitchBellMovie

namespace Rule30.Quick.Seven.Library.Steer.Switch.Bell
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin (Port Fits place)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin.Passage (Verdict)
open Rule30.Rotor.Front.Pair.Compass.Queue

/-! An arbitrary finite number of attempts can use the same
sticky low bit. In the diagnostic version the entire initial
row is independent of which attempts succeed. -/

def listen (b : Bool) := Gate.conj.op (!b)
def tries (w : List Bool) := w.map listen
def request (b : Bool) := Action.input .conj true (!b)
def changes (w : List Bool) := w.map request
def idle (n : Nat) := List.replicate n Op.keep

theorem sticky (w : List Bool) (s : Bool) :
    (!eval (tries w) s)=(!s || w.any id) := by
  induction w generalizing s with
  | nil => cases s <;> rfl
  | cons b w ih =>
    rw [show tries (b::w)=listen b::tries w by rfl,eval,ih,List.any_cons]
    cases s <;> cases b <;> cases w.any id <;> rfl

theorem compiled (w : List Bool) :
    Verdict (fun t => run (code (tries w) true) t 2) (w.any id)
      (Flare.Pin.due (period w.length)) := by
  have q := alarm (loaded (tries w) true)
  rw [sticky,show (tries w).length=w.length by simp [tries]] at q
  exact q

theorem untouched (w : List Bool) : (changes w).map Action.raw=idle w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [show changes (b::w)=request b::changes w by rfl,List.map_cons,ih,
      List.length_cons,idle,idle,List.replicate_succ]
    rfl

theorem changed (w : List Bool) : (changes w).map Action.sent=tries w := by
  rw [changes,List.map_map]
  rfl

theorem sampled (w : List Bool) :
    Verdict (movie (changes w) (code (idle w.length) true) (origin w.length))
      (w.any id) (Flare.Pin.due (period w.length)) := by
  have q := trace (changes w) true
  rw [untouched,changed,sticky,show (changes w).length=w.length by simp [changes]] at q
  exact q

theorem firstPin (v : List Op) (g : Gate) (s b c : Bool) (i : Int)
    (l : i≠site g (origin (v.length+1))) :
    code (g.op b::v) s i=code (g.op c::v) s i := by
  simp only [code,List.length_cons,layout,splice,rewrite g b c _ _ l]

theorem firstBit (v : List Op) (g : Gate) (s b : Bool) :
    code (g.op b::v) s (site g (origin (v.length+1)))=g.raw b :=
  (loaded (g.op b::v) s).pin

theorem move (b : Bool) (x : Row) (j : Int) :
    (request b).issue x j=fun i => if i=j-6 then !b else x i := by
  funext i
  rw [request,Action.issue,setPin,show site .conj j=j-6 by simp only [site,Gate.key];omega]
  rfl

end Rule30.Quick.Seven.Library.Steer.Switch.Bell
