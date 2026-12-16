import Rule30.DoubleRelayBobbinTrackLatchJitterTapePairRun
import Rule30.DoubleRelayBobbinTrackLatchJitterTapeSingle

/-! Every symbol in a recovered raw tape agrees with an actual Rule 30
observation. Neither that bit nor any intermediate date is required
by the two-timestamp decoder. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent.Tape.Physical
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open TrackClock (strobes)
open TrackOrigin (literalClock)
set_option Elab.async false

def sample (p : CTS.Program) (w : Word) (k : Nat) :=
  run ((TrackOrigin.literal p).row w) (TrackOrigin.dates p w k)
    (TrackOrigin.site p w.length (TrackOrigin.source p w) k+↑(TrackOrigin.age p w))

def Window (p : CTS.Program) (w : Word) (k : Nat) (v : Word) :=
  ∀i,i<v.length → some (sample p w (k+i))=v[i]?

variable {p : CTS.Program} {w v : Word} {k t a e n d x y : Nat}

theorem window (live : ∀j,line p w j≠[]) (k : Nat) : Window p w k (line p w k) := by
  intro i l
  have y := (Timing.cut (iterateSource CTS.next (CTS.initial p w) k) i l).2
  rw [←Code.plus] at y
  rw [sample,TrackOrigin.genuine (live _),ForwardLoom.Spur.heads]
  change _=(line p w k)[i]?
  change (line p w (k+i)).head?=(line p w k)[i]? at y
  rw [←y]
  obtain ⟨b,u,z⟩ := List.exists_cons_of_ne_nil (live (k+i))
  rw [z]
  rfl

def tick (p : CTS.Program) (w : Word) (a e k : Nat) :=
  a+2^e*TrackOrigin.dates p w k

def rank (p : CTS.Program) (w : Word) (e k : Nat) :=
  e+(w.length+1)+Missing.rank p+3*k

theorem aligned (live : ∀i,line p w i≠[]) (k a e : Nat) :
    tick p w a e k=a+2^e+Single.signal (line p w k) (rank p w e k) := by
  rw [tick,Single.literal live,Nat.mul_add,Nat.mul_one,←Nat.add_assoc,
    Single.signal,Single.signal,←Nat.mul_assoc,←Nat.pow_add]
  congr 3
  unfold rank
  omega

theorem divisible (live : ∀i,line p w i≠[]) (k a e : Nat) :
    2^(rank p w e k+1)∣tick p w a e k-(a+2^e) := by
  rw [aligned live,Nat.add_sub_cancel_left,Single.signal,Nat.pow_succ]
  refine Nat.mul_dvd_mul (Nat.dvd_refl _) ?_
  have := Queue.twice (line p w k)
  exact ⟨Queue.body (line p w k)/2+2,by omega⟩

theorem rounded (live : ∀i,line p w i≠[]) (l : k<t) (b : d+2≤rank p w e k)
    (f : Close d (tick p w a e k) x) (g : Close d (tick p w a e t) y) :
    measure (pack d x) y=2^(e+(w.length+1))*(strobes p w t-strobes p w k) := by
  have y1 := Missing.ordered (TrackOrigin.rises live) _ _ (Nat.le_of_lt l)
  have h : tick p w a e k≤tick p w a e t :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ y1) _
  have z : 2^(d+3)∣tick p w a e t-tick p w a e k := by
    have c : a+2^e≤tick p w a e k := by rw [aligned live];omega
    rw [show tick p w a e t-tick p w a e k=
      (tick p w a e t-(a+2^e))-(tick p w a e k-(a+2^e)) by omega]
    exact Nat.dvd_sub (Nat.dvd_trans (Nat.pow_dvd_pow 2
        (by unfold rank at *;omega)) (divisible live t a e))
      (Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) (divisible live k a e))
  rw [round f g h z,tick,tick,Nat.add_sub_add_left,←Nat.mul_sub,
    TrackOrigin.date (live _),TrackOrigin.date (live _),Nat.add_sub_add_left,
    ←Nat.mul_sub,←Nat.mul_assoc,←Nat.pow_add]

theorem pair (live : ∀i,line p w i≠[]) (wide : 5≤(line p w k).length) (l : k<t)
    (b : d+2≤rank p w e k) (f : Close d (tick p w a e k) x) (g : Close d (tick p w a e t) y) :
    let u := line p w k
    let v := line p w t
    Pair.inspect true (measure (pack d x) y)=
      if Pair.Ready true (t-k) u v then some (u,t-k,v) else none := by
  rw [rounded live l b f g]
  apply Pair.snapshot _ (Pair.common p w l) (live t)
  rw [Relation,payment,if_pos rfl,(identifies live wide l _).1,Nat.add_right_comm]
  exact Strobe.gap live l _

variable (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem raw (l : k<t) (f : Close 282 (literalClock q s k) x)
    (g : Close 282 (literalClock q s t) y) :
    let u := line Script.program (Script.tape q s) k
    let v := line Script.program (Script.tape q s) t
    Pair.inspect true (measure (pack 282 x) y)=
      if Pair.Ready true (t-k) u v then some (u,t-k,v) else none := by
  have h : 284≤Missing.rank Script.program := minimum Script.P
  apply pair (TrackOrigin.live q s) (Strobe.width (Script.correct q s) k) l
    (a:=0) (e:=0) (by unfold rank;omega)
  · simpa only [tick,Nat.pow_zero,Nat.one_mul,Nat.zero_add] using f
  simpa only [tick,Nat.pow_zero,Nat.one_mul,Nat.zero_add] using g

theorem genuine (k : Nat) :
    ∃v,Single.decode (literalClock q s k)=some v ∧ Window Script.program (Script.tape q s) k v :=
  ⟨_,Single.script q s k,window (TrackOrigin.live q s) k⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent.Tape.Physical
