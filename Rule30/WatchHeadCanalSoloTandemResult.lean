import Rule30.WatchHeadCanalSoloTandemBoard

/-! A timing bit genuinely present at both polarities on a generated
phase-four command. A selected receiver answers the generated head,
with latency controlled by the actual neighboring cell. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Tandem
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll)
open Packet (agree)
open Fast (Clock)
open TrackBeacon (Word queue tip)
open Triple (ray flip adjacent)
open TrackSingleton (age rank place scale unit adjust pointer goal elapsed tick epoch)
open TrackSync (Good payload index words size)
set_option maxHeartbeats 350000
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track

namespace Selected
variable {h : Nat} {w : Word} {b : Bool}
variable (g : TrackSync.Good h w b) (c : Bool) (n : Nat)

include g in
theorem ages :
    TrackSingleton.tick clock TrackSync.payload w (TrackSync.index h)<atTime h w false ∧
    atTime h w false<atTime h w true ∧
    atTime h w true<TrackSingleton.tick clock TrackSync.payload w (TrackSync.index h+1) :=
  window clock (TrackSync.index h) TrackSync.payload w speed (g.live _ (Nat.le_refl _))

include g in
theorem genuine : both (live w) (position h) (atTime h w c) b c :=
  sample clock (TrackSync.index h) TrackSync.payload w speed (compatible g) c

include g in
theorem bothDates (a : Bool) :
    both (device h w c n) (position h) (atTime h w a) b a :=
  Adapter.bothKeep (live w) (position h) (atTime h w c) n (power w) (genuine g a)

include g in
theorem stage :
    contact (run (device h w c n).x (atTime h w c)) (Retry.start (atTime h w c) n) b c :=
  Adapter.prepared (live w) (position h) (atTime h w c) n (power w) (genuine g c)

include g in
theorem alarm : Alarm (device h w c n).x ↔
    Weave.Stops (DoubleRelay.Bobbin.Track.machine TrackSync.payload).compile (false,w) :=
  (Adapter.signal (live w) (position h) (atTime h w c) n (power w) (genuine g c)).trans g.stops.symm

include g in
theorem seats :
    let t := atTime h w c
    let j := Retry.start t n
    let x := (device h w c n).x
    Retry.Ready (run x t) j false ∧ run x t (j+78)=b ∧ run x t (j+79)=c :=
  code (stage g c n)

theorem sends (u : TrackSync.Good h w false) (c : Bool) (n : Nat) :
    let t := atTime h w c
    let j := Retry.start t n
    let x := (device h w c n).x
    Retry.Ready (run x (t+11*lap c)) (j+↑(lap c)) true := by
  dsimp only
  rw [run_add]
  exact accepted (stage u c n)

theorem quiet (u : TrackSync.Good h w true) (c : Bool) (n : Nat) :
    let t := atTime h w c
    let j := Retry.start t n
    let x := (device h w c n).x
    Present (run x (t+66)) (j+6) true ∧ ¬Alarm x := by
  dsimp only
  rw [run_add,alarm u c n,u.stops]
  exact ⟨locked (stage u c n),by decide⟩

include g in
theorem earlyIgnored :
    let x := device h w true n
    both x (position h) (atTime h w false) b false ∧
    (∀s≤atTime h w false,run x.x s 0=beatAt 0 s 0) ∧
    both x (position h) (atTime h w true) b true :=
  ⟨bothDates g true n false,fun s l => Adapter.before (live w) (position h) (atTime h w true)
     n (power w) s (Nat.lt_of_le_of_lt l (ages g).2.1),bothDates g true n true⟩

theorem occurs (h : Nat) (b c : Bool) (n : Nat) :
    ∃w,TrackSync.Good h w b ∧
      contact (run (device h w c n).x (atTime h w c)) (Retry.start (atTime h w c) n) b c :=
  ⟨TrackSync.exampleWord h b,TrackSync.existsAt h b,stage (TrackSync.existsAt h b) c n⟩

theorem oddCopies {q : Clock} {r t : Nat} {a b : Bool} (s : both q r t b a) (m : Nat) :
    both q r (t+q.P*2^r*(2*m+1)) (!b) a := by
  induction m with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add,Nat.mul_one,both,Triple.flip,repeatEast,
      s.1,s.2];exact ⟨rfl,rfl⟩
  | succ m ih =>
    rw [show 2*(m+1)+1=2*m+1+1+1 by omega,Nat.mul_succ,Nat.mul_succ,
      ←Nat.add_assoc,←Nat.add_assoc,both,Triple.flip,Triple.flip,repeatEast,repeatEast]
    rw [ih.1,ih.2];simp

def copy (h : Nat) (w : Word) (c : Bool) (m : Nat) :=
  atTime h w c+half clock (TrackSync.index h)*(2*m+1)

include g in
theorem later (m : Nat) :
    both (device h w c n) (position h) (copy h w c m) (!b) c :=
  Adapter.bothKeep (live w) (position h) (atTime h w c) n (power w)
    (oddCopies (genuine g c) m)

theorem copiesWithin (q : Clock) (k : Nat) (e : q.P=2^96) (P w : Word)
    (l : TrackBeacon.queue P w k≠[]) (a : k%8=4) (c : Bool) (m : Nat) (u : m<2^33) :
    date q k P w c+66<date q k P w c+half q k*(2*m+1) ∧
      date q k P w c+half q k*(2*m+1)<TrackSingleton.tick q P w (k+1) := by
  have r : TrackSingleton.rank k=3*k+61 := by
    rw [TrackSingleton.rank,TrackSingleton.place,TrackSingleton.ahead,a];change 3*k+3*20+1=3*k+61;omega
  have d := gap q k P w l
  have z : half q k*2^35=q.P*2^(3*k+96) := by
    rw [half,Nat.mul_assoc,←Nat.pow_add,r,show 3*k+61+35=3*k+96 by omega]
  have y := ordering q k e
  have v : delay q k c≤6*half q k := by cases c <;> omega
  have j : 66<half q k := by
    rw [half,e,←Nat.pow_add]
    exact Nat.lt_of_lt_of_le (by decide : 66<2^96) (Nat.pow_le_pow_right (by decide) (by omega))
  have p := Nat.mul_le_mul_left (half q k) (show 1≤2*m+1 by omega)
  rw [Nat.mul_one] at p
  have f := Nat.mul_le_mul_left (half q k) (show 2*m+1+6≤2^35 by omega)
  rw [Nat.mul_add _ _ 6,z] at f
  unfold date
  omega

theorem rejected (u : TrackSync.Good h w true) (c : Bool) (n m : Nat) (r : m<2^33) :
    let q := device h w c n
    let t := atTime h w c
    let d := copy h w c m
    Present (run q.x (t+66)) (Retry.start t n+6) true ∧
    t+66<d ∧ d<TrackSingleton.tick clock TrackSync.payload w (TrackSync.index h+1) ∧
    both q (position h) d false c ∧ ¬Alarm q.x := by
  have a := copiesWithin clock _ speed TrackSync.payload w (u.live _ (Nat.le_refl _))
    (TrackSync.phase h) c m r
  exact ⟨(quiet u c n).1,a.1,a.2,later u c n m,(quiet u c n).2⟩

end Selected
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Tandem
