import Rule30.DoubleRelayBobbinTrackPostForecast

/-! Use the receiver's own column to schedule its appointments. A prefix
strictly shorter than the command date already gives its date, site,
current logical word, and the future arrival time. This is an external
algorithm on a growing prefix, without a bound on computation time. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Scope
open TrackChime.Courier
open HiddenTile.Ivy.Fifo (Word)
open TrackTriplet (stream init)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 1500000
open TrackTriplet (init stream)

variable {P w : Word} {H : Prop} {s u : Nat → Bool} {n : Nat}

def observer (P w : Word) (s : Nat → Bool) (n : Nat) :=
  feed (TrackUniform.gate P w).P 38 (east P w) s n

def appointment (P w : Word) (s : Nat → Bool) (n i : Nat) :=
  (observer P w s n).report (Latch.table P) (init w) i

def receipt (t : Nat) (x : Int) := t+64360*(x-164).toNat

def predict (P w : Word) (s : Nat → Bool) (n m : Nat) :=
  (appointment P w s n (calendar P.length w.length m)).map (fun q=>receipt q.1 q.2)

theorem limited (P w : Word) (o : ∀i<n,s i=u i) : observer P w s n=observer P w u n := by
  unfold observer feed
  rw [finite (fun _ _=>rfl) o]

theorem equivalent (c : Clock) (P w : Word) (i : Nat) :
    Reader.schedule c (Latch.table P) (init w) i=schedule c P w i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Reader.schedule,schedule,ih];rfl

variable (h : Latch.Emitter P w H)

theorem feeds (a : Samples h n s) : (observer P w s n).Fits (clock h) :=
  fits (c:=clock h) (by change (38:Int)≤164;decide) (fun j l=>literal h j (by omega)) a

theorem horizon_eq (i : Nat) : radius (clock h) i=horizon h i := by
  rw [radius,tap];omega

theorem forecast (a : Samples h n s) (i : Nat) :
    appointment P w s n i =
      if horizon h i<n then some (tick (clock h) P w i,pin (clock h) P w i) else none := by
  rw [appointment,Feed.exact (feeds h a),horizon_eq,Reader.pin,Reader.tick,equivalent]
  rfl

theorem contents (a : Samples h n s) (i : Nat) (f : horizon h i<n) :
    (appointment P w s n i).map
      (fun q=>Reader.Leak.queue (TrackUniform.gate P w).P 38 i q.1 q.2) =
    some (HiddenTile.Ivy.Fifo.line (Latch.table P) (init w) i) :=
  Feed.queue (feeds h a) (p:=Latch.table P) (w:=init w) h.ongoing
    (show radius (clock h) i<(observer P w s n).n by rw [horizon_eq];exact f)

theorem predicted (a : Samples h n s) (m : Nat) :
    predict P w s n m =
      if horizon h (log h m).rank<n then some (log h m).receipt else none := by
  have v := (all h m).1
  rw [predict,←plan h m,forecast h a,v.1,v.2]
  split
  · change some (receipt (log h m).date (log h m).site)=some (log h m).receipt
    rw [receipt,Record.site,here,Record.receipt,
      show ((164:Int)+↑(log h m).hops-164).toNat=(log h m).hops by omega]
  rfl

theorem lead (m : Nat) : m<horizon h (log h m).rank ∧
    horizon h (log h m).rank+20002≤(log h m).date ∧
    (log h m).date<(log h m).receipt := by
  have a := punctual h (log h m).rank
  rw [(all h m).1.1] at a
  have b := rank h m
  have c := extent h (log h m).rank
  have d := (Front.armed h m).2
  unfold Record.receipt
  omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Scope
