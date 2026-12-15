import Rule30.CompassQueueFlareDispatchQueue

/-! The payload adds one zero to the ordinary rule. Its rank is
the rightmost cell separating the two completed raw tapes, on the
same reader. A one-cell intervention destroys the terminal parse,
retaining exactly the ordinary ray from that rank to the east. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dispatch
open Fast (Clock)
open Pulse (Word)
open Binary (age)
open Ruler (frame)

variable (u : Word)

def reduced := tail u++normal
def ordinaryTime := age (stepNo u) (reduced u)-baseAge u
def beforeWrite := Binary.elapsed program (tape u true) (writer u)

theorem firstAge :
    baseAge u+beforeWrite u=age (writer u) (true::tail u) := by
  have h := Binary.reaches (p:=program) (k:=writer u) (literal u true).2.2
    (fun i l => reached u _ (by unfold stepNo;omega))
  have q : (stateAt u true (writer u)).tape=true::tail u := by rw [generated];rfl
  unfold stateAt at q
  rw [q] at h
  exact h.2.1

theorem writtenAge :
    baseAge u+horizon u=age (stepNo u) (result u) := by
  have h := (Binary.reaches (literal u true).2.2 (reached u)).2.1
  have q : (stateAt u true (stepNo u)).tape=result u := by rw [emitted];rfl
  unfold Binary.elapsed at h
  unfold stateAt at q
  rw [q] at h
  exact h

theorem ordinaryAge :
    baseAge u+ordinaryTime u=age (stepNo u) (reduced u) ∧
    beforeWrite u<ordinaryTime u := by
  have h : age (writer u) (true::tail u)+2^writer u=age (stepNo u) (tail u) := by
    rw [stepNo,age,age,Binary.body,Nat.pow_succ,Nat.mul_assoc,←Nat.mul_succ]
    congr 1
    simp [Bool.toNat]
    omega
  have l : age (stepNo u) (tail u)≤age (stepNo u) (reduced u) := by
    rw [age,age,reduced,Binary.appended]
    apply Nat.mul_le_mul_left
    omega
  have v := firstAge u
  have := Nat.two_pow_pos (writer u)
  unfold ordinaryTime
  omega

theorem ordinaryGap : ordinaryTime u+2^(rank u+1)=horizon u := by
  have a : age (stepNo u) (reduced u)+2^(rank u+1)=age (stepNo u) (result u) := by
    rw [age,age,reduced,result,Binary.appended,Binary.appended,rank,
      show stepNo u+(tail u).length+2+1=stepNo u+((tail u).length+3) by omega,
      Nat.pow_add 2 (stepNo u),←Nat.mul_add,Nat.pow_add,
      show Binary.body normal=4 by decide, show Binary.body alarm=8 by decide]
    congr 1
    omega
  have g := writtenAge u
  have v := (ordinaryAge u).1
  omega

theorem liveDelay : beforeWrite u+2^(rank u+1)<horizon u := by
  have g := ordinaryGap u
  have v := (ordinaryAge u).2
  omega

theorem rightmost :
    Rightmost (frame (row u true) (due u)) (frame (row u true) (22*ordinaryTime u))
      ((watch u true).tap (rank u+1)) := by
  have h := (watch u true).front (ordinaryTime u) (rank u+1)
  rw [ordinaryGap] at h
  exact h

theorem baseline :
    Binary.parse (watch u true) 5 (frame (row u true) (22*ordinaryTime u))
      (stepNo u) (reduced u)=true := by
  have l := (Binary.reaches (literal u true).2.2 (reached u)).2.2
  change (stateAt u true (stepNo u)).tape.length≤
    Binary.capacity (watch u true) 5 (stepNo u) at l
  rw [emitted] at l
  change (result u).length≤_ at l
  have b : (reduced u).length≤Binary.capacity (watch u true) 5 (stepNo u) := by
    rw [result,List.length_append,show alarm.length=3 by decide] at l
    rw [reduced,List.length_append,show normal.length=2 by decide]
    omega
  exact (Binary.parsed (watch u true) (n:=ordinaryTime u) (ordinaryAge u).1 b ..).mpr ⟨rfl,rfl⟩

def clipped := Copy.flip (run (row u true) (due u)) (siteAt u)
def altered : Row := fun i => clipped u (i+↑(due u))

theorem value (i : Int) :
    altered u i=if i=(watch u true).tap (rank u+1)
      then !(frame (row u true) (due u) i) else frame (row u true) (due u) i := by
  rw [altered,clipped,Copy.flip,←landing u true,frame]
  simp

theorem upper (i : Int) (h : (watch u true).tap (rank u+1)≤i) :
    altered u i=frame (row u true) (22*ordinaryTime u) i := by
  rw [value]
  split
  · rename_i a
    rw [a]
    exact (Bool.eq_not_of_ne (rightmost u).1.symm).symm
  exact (rightmost u).2 _ (by omega)

theorem revoked :
    Binary.parse (watch u true) 5 (altered u) (stepNo u) (result u)=false := by
  have h := emits u
  apply Bool.eq_false_iff.mpr
  intro v
  rw [Binary.parse,Clock.check,Clock.band] at h v
  have l : rank u+1<Binary.bits (watch u true) 5 (stepNo u) (result u) := by
    rw [(depth u).1,Binary.bits]
    omega
  have a := (watch u true).decreasing l
  have g : (watch u true).tap (rank u+1)≤(watch u true).d := by unfold Clock.tap;omega
  have y := (v _ a g).trans (h _ a g).symm
  rw [value,if_pos rfl] at y
  simp at y

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dispatch
