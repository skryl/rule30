import Rule30.WatchHeadCanalSoloTandemSeek

/-! Two classes of actual Track states differ at the target ray
by a half-period. The entire strict eastern history is identical. -/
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

def Aligned (k : Nat) (u : Word) (b : Bool) :=
  if b then TrackSingleton.goal k<u.length ∧ TrackBeacon.tip u=false
  else 0<TrackSingleton.goal k ∧ u.length=TrackSingleton.goal k ∧ TrackBeacon.tip u=true

theorem compatible {h : Nat} {w : Word} {b : Bool} (g : TrackSync.Good h w b) :
    Aligned (TrackSync.index h) (TrackBeacon.queue TrackSync.payload w (TrackSync.index h)) b := by
  have r : TrackSingleton.goal (TrackSync.index h)=8 := by
    rw [TrackSingleton.goal,TrackSync.phase]
  rw [g.output,Aligned,r]
  cases b <;> decide +kernel

variable (q : Clock) {k : Nat} {u : Word} {b : Bool}

def offset (q : Clock) (k : Nat) (b : Bool) :=
  if b then reference q k else reference q k+2^(TrackSingleton.rank k)

theorem alignedLow (s : Aligned k u b) :
    2^(3*k)*TrackSingleton.low q k u.length (TrackBeacon.tip u)=offset q k b := by
  cases b
  · change 0<TrackSingleton.goal k ∧ u.length=TrackSingleton.goal k ∧ TrackBeacon.tip u=true at s
    rw [TrackSingleton.low,s.2.1,s.2.2,Bool.toNat_true,TrackSingleton.atEnd k s.1,
      Nat.mul_succ,offset,if_neg (by decide),reference,TrackSingleton.rank,
      show 3*k+TrackSingleton.place k+1=3*k+(TrackSingleton.place k+1) by omega,
      Nat.pow_add 2 (3*k),Nat.pow_succ]
    unfold TrackSingleton.unit
    simp only [Nat.mul_add,Nat.mul_two]
    omega
  change TrackSingleton.goal k<u.length ∧ TrackBeacon.tip u=false at s
  rw [TrackSingleton.low,s.2,Bool.toNat_false,Nat.add_zero,
    TrackSingleton.beyond s.1,Nat.add_zero,offset,if_pos rfl];rfl

theorem sameBand (s : Aligned k u b) (t : Nat) (i : Int)
    (l : q.tap (TrackSingleton.rank k)≤i) :
    Ruler.frame (q.row (TrackSingleton.age q k u)) t i=
      Ruler.frame (q.row (offset q k b)) t i := by
  refine Ruler.same (a:=q.tap (TrackSingleton.rank k)) ?_ t _ l
  intro a lo
  rw [TrackSingleton.age,Nat.mul_add,alignedLow q s,TrackSingleton.scale,
    ←Nat.mul_assoc (2^(3*k)) (2^96),←Nat.pow_add]
  have g := (TrackSingleton.layout k).2.1
  exact q.periodic _ _ _ a (Int.lt_of_lt_of_le
    (q.decreasing (by unfold TrackSingleton.rank;omega)) lo)

theorem target (e : q.P=2^96) (s : Aligned k u b) (c : Bool) :
    let a := Ruler.frame (q.row (TrackSingleton.age q k u)) (delay q k c)
    let i := q.tap (TrackSingleton.rank k)
    a i=b ∧ a (i+1)=c := by
  dsimp only
  rw [sameBand q s _ _ (by omega),sameBand q s _ _ (by omega),
    Clock.row,←Ruler.add]
  obtain ⟨a,y⟩ := (chosen q k e c).2.2
  cases b
  · rw [offset,if_neg (by decide),Nat.mul_add,Nat.add_right_comm]
    change Triple.ray q _ (anchor q k+delay q k c+q.P*2^(TrackSingleton.rank k))=false ∧
        east q _ (anchor q k+delay q k c+q.P*2^(TrackSingleton.rank k))=c
    rw [Triple.flip,repeatEast,a,y];exact ⟨rfl,rfl⟩
  rw [offset,if_pos rfl];exact ⟨a,y⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Tandem
