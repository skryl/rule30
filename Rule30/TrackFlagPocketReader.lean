import Rule30.TrackFlagPocketDelay

/-! A smaller detector on the identical one-cell path. Restoring
an exhausted or failed pointer may change the internal registers.
The report and the comparison against each future digit agree. -/
namespace Rule30.TrackPairRead.Pocket
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Slate
open TrackFlag.Slate.Registers (Buffer image fresh push pushed)
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {p : CTS.Program}

structure Reader (p : CTS.Program) where
  delay : Delay
  packet : Packet p

def start (p : CTS.Program) : Reader p :=
  ⟨.watch (.cold 0),packPacket (fresh p)⟩

def step (s : Reader p) (b : Bool) : Reader p × Bool :=
  let v := Solo.sample (third s.delay) (unfoldPacket s.packet) b
  (⟨next s.delay b,packPacket v.1⟩,v.2)

def state (p : CTS.Program) (f : Nat → Bool) : Nat → Reader p
  | 0 => start p
  | t+1 => (step (state p f t) (f t)).1

def hit (p : CTS.Program) (f : Nat → Bool) (t : Nat) :=
  (step (state p f t) (f t)).2

def same (r : Reader p) (s : Solo.State p) :=
  marker r.delay=s.front ∧ first r.delay=s.first ∧ second r.delay=s.second ∧
    third r.delay=s.third ∧
    reduce (image (unfoldPacket r.packet))=reduce (image s.buffer)

theorem sampling {s t : Buffer p} (h : reduce (image s)=reduce (image t)) (v b : Bool) :
    (reduce (image (Solo.sample v s b).1),(Solo.sample v s b).2)=
    (reduce (image (Solo.sample v t b).1),(Solo.sample v t b).2) := by
  cases v with
  | false => exact congrArg (fun z => (z,false)) h
  | true =>
    have j (r : Buffer p) :
        (reduce (image (Solo.sample true r b).1),(Solo.sample true r b).2)=
        (reduce (feed (reduce (image r)) b).1,(feed (reduce (image r)) b).2) :=
      (congrArg (fun z => (reduce z.1,z.2)) (pushed r b)).trans (fed _ _).symm
    rw [j,j,h]

theorem consistent {r : Reader p} {s : Solo.State p} (h : same r s) (b : Bool)
    (y : short (image (Solo.transition s b).1.buffer)) :
    same (step r b).1 (Solo.transition s b).1 ∧ (step r b).2=(Solo.transition s b).2 := by
  obtain ⟨a,c,d,e,g⟩ := h
  obtain ⟨m,n,i,j⟩ := timing r.delay b
  rw [a] at m n
  let z := Solo.sample (third r.delay) (unfoldPacket r.packet) b
  have f : (reduce (image z.1),z.2)=
      (reduce (image (Solo.transition s b).1.buffer),(Solo.transition s b).2) := by
    unfold z;rw [e]
    exact sampling g _ _
  have k := congrArg Prod.fst f
  dsimp only at k
  have u : valid z.1.core := by
    unfold z Solo.sample;split
    · exact pushing (loaded _) _
    exact loaded _
  have l : short (image z.1) := by
    change short (reduce (image z.1))
    rw [k]
    exact y
  exact ⟨⟨m,n,i.trans c,j.trans d,(packed u l).trans k⟩,congrArg Prod.snd f⟩

theorem active (a : Solo.Stamp p) (w : Word) (t : Nat) :
    short (image (Solo.state p (Solo.view p ((Queue.code p).row w)) t).buffer) := by
  rw [Solo.stored a w t]
  exact compact ..

theorem follows (a : Solo.Stamp p) (w : Word) (t : Nat) :
    let f := Solo.view p ((Queue.code p).row w)
    same (state p f t) (Solo.state p f t) := by
  dsimp only
  induction t with
  | zero => exact ⟨rfl,rfl,rfl,rfl,packed (initial p) (active a w 0)⟩
  | succ t ih =>
    rw [state,Solo.state]
    exact (consistent ih _ (active a w (t+1))).1

theorem agrees (a : Solo.Stamp p) (w : Word) (t : Nat) :
    let f := Solo.input (TrackFlag.Slate.Shift.strobe p) ((Queue.code p).row w)
    hit p f t=Solo.hit p f t := by
  have q : Solo.input (TrackFlag.Slate.Shift.strobe p)=Solo.view p := by
    funext x j;rw [Solo.input,Solo.addressCorrect];rfl
  rw [q]
  exact (consistent (follows a w t) _ (active a w (t+1))).2

end Rule30.TrackPairRead.Pocket
