import Rule30.TrackFlagWalkCalendar

/-! The blank interval holds exactly for a genuine halting history.
It suffices to inspect one phase. At a matching phase an even larger
suffix agrees with the original one-tick header row. -/
namespace Rule30.TrackFlag.Walk
open Rotor.Front.Pair.Compass
open Ruler (frame)
open Queue (panel body)
open TrackPairRead
open Glide (P pos)
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2400000

def index (p : CTS.Program) (w : Word) (e : Nat) :=
  body w+1+phase e (request p e)

def wins (p : CTS.Program) (w : Word) (e : Nat) :=
  plan p e=w++written p (plan p e)

variable {p : CTS.Program} {e : Nat} {w : Word}

theorem snapshot (p : CTS.Program) (w : Word) (e : Nat) :
    frame ((Queue.code p).row w) (date p e)=(panel p).stream (index p w e) := by
  rw [Queue.encoded,Queue.install,Queue.Panel.deck]
  change (panel p).after ((panel p).stream (Queue.launch 0 w)) _=_
  rw [(panel p).clock,Queue.formula,Nat.pow_zero,Nat.one_mul]
  rfl

theorem marker (p : CTS.Program) (w : Word) (e : Nat) :
    frame ((Queue.code p).row w) (date p e) (ray e+2*↑(duration e))=true := by
  rw [snapshot,show ray e+2*↑(duration e)=(panel p).source by
    have f : (panel p).source=(-2:Int) := rfl
    unfold ray depth
    omega]
  exact (((panel p).blank 0 _).mp (((panel p).reset _ 0).mpr (by simp))).1

theorem equation (g : valid p e) (w : Word) :
    index p w e+height (plan p e).length=
    3*cycle e+(body w+1+delay (plan p e) (written p (plan p e))) := by
  have f := small g
  have m := abundant e
  unfold exponent at m
  rw [index,request,if_pos g,phase]
  omega

theorem winning (g : valid p e) (h : wins p w e) : index p w e=3*cycle e := by
  have f := equation g w
  have b : body (plan p e)<height (plan p e).length := Queue.bounded _
  have a : (plan p e).length-(written p (plan p e)).length=w.length := by
    have := congrArg List.length h
    rw [List.length_append] at this
    omega
  have y := congrArg body h
  rw [Queue.append] at y
  change body (plan p e)=body w+height w.length*body (written p (plan p e)) at y
  rw [delay,a] at f
  omega

theorem exact (g : valid p e)
    (h : 2^(3*(plan p e).length+3) ∣ index p w e) : wins p w e := by
  have d : height ((plan p e).length+1) ∣ 3*cycle e := by
    apply Nat.dvd_mul_left_of_dvd
    exact Nat.pow_dvd_pow 2 (by rw [Nat.mul_succ];exact enough g)
  rw [show 3*(plan p e).length+3=3*((plan p e).length+1) by omega] at h
  change height ((plan p e).length+1) ∣ index p w e at h
  obtain ⟨m,a⟩ := h
  obtain ⟨j,b⟩ := d
  have f := equation g w
  have k : j≤m := by
    by_cases y : m+1≤j
    · have v := Nat.mul_le_mul_left (height ((plan p e).length+1)) y
      rw [Nat.mul_succ,←a,←b,up] at v
      omega
    omega
  have l := g.2
  apply align ((plan p e).length-(written p (plan p e)).length) (m-j) _ _ _ (by omega)
  have u : body (plan p e)<height (plan p e).length := Queue.bounded _
  rw [delay] at f
  have ix := Nat.mul_le_mul_left (height ((plan p e).length+1)) k
  rw [←a,←b] at ix
  rw [Nat.mul_sub,←a,←b]
  omega

theorem untouched (g : valid p e) (h : wins p w e) :
    ∀i,ray e-1≤i → frame ((Queue.code p).row w) (date p e) i=frame (panel p).e.seed 1 i := by
  intro i y
  let q := panel p
  have k := Serial.deep q (exponent e)
  have a : q.source=(-2:Int) := rfl
  have l : q.tap (exponent e)<i := by unfold ray depth duration at y;unfold exponent at k ⊢;omega
  have v := q.periodic 0 (exponent e) 3 i l
  rw [Nat.zero_add,Nat.mul_comm _ 3,q.fromSeed 0,Nat.mul_zero,Nat.zero_add] at v
  rw [snapshot,winning g h]
  exact v

theorem empty (g : valid p e) (h : wins p w e) :
    ∀i,ray e-1≤i → i< -2 → frame ((Queue.code p).row w) (date p e) i=false := by
  intro i l u
  rw [untouched g h i l,frame]
  exact ((panel p).e.start.after 1).2 _ (by change _<(0:Int)-_;omega)

theorem far (g : valid p e) :
    ray e≤(panel p).tap (3*(plan p e).length+3) := by
  let n := 3*(plan p e).length
  have h := TrackPairRead.far (panel p) (n+1) 2 (by decide)
  have a : size (panel p) (n+1)=2*size (panel p) n := by
    unfold size
    rw [show n+1+2=n+2+1 by omega,Nat.pow_succ]
    ac_rfl
  have k : size (panel p) n<e := scale g
  have l : (panel p).source=(-2:Int) := rfl
  rw [a,show n+1+2=3*(plan p e).length+3 from rfl] at h
  unfold ray depth duration
  omega

theorem recognized (g : valid p e)
    (h : clear ((Queue.code p).row w) (date p e) (ray e) (duration e)) :
    wins p w e := by
  have a : (panel p).source=(-2:Int) := rfl
  have m := marker p w e
  unfold clear at h
  rw [snapshot] at h m
  apply exact g
  apply ((panel p).reset _ _).mp
  apply ((panel p).blank _ _).mpr
  have f : ray e+2*↑(duration e)=(panel p).source := by unfold ray depth;omega
  rw [f] at m
  refine ⟨m,?_⟩
  intro i l u
  have b := far g
  exact h i (by omega) (by omega)

theorem result (g : valid p e) :
    (∀j,j<duration e → quiet ((Queue.code p).row w) (date p e+j) (ray e)) ↔
      wins p w e := by
  rw [triangle]
  refine ⟨recognized g,?_⟩
  intro h i l u
  apply empty g h i (by omega)
  unfold ray depth at u
  omega

end Rule30.TrackFlag.Walk
