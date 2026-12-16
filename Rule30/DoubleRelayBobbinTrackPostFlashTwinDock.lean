import Rule30.DoubleRelayBobbinTrackPostFlashTwinRead
import Rule30.FlarePinPassage

/-! Mount the two equal-time outputs at one generated contact. Only
strictly earlier boundary pairs are used in the western preparation.
The installation is a finite change on the west of a period-143 row
and retains the whole eastern source cone. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Twin
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short)
open Quick.Seven.Library.Steer.Back (repair restore)
set_option Elab.async false

def alignment (t : Nat) :=
  let d := (16*t+14)/13
  2*(d+(4*t+11-d%11)%11)

theorem fit (t : Nat) :
    32*↑t+13≤site (alignment t) ∧ (13*↑(alignment t)+39*↑t:Int)%143=0 ∧
    parity (alignment t)=false := by
  simp only [site,alignment,parity,decide_eq_false_iff_not]
  omega

def mouth (t : Nat) := site (alignment t)+12

def shift (t : Nat) (i : Int) := mouth t-i

def template (t : Nat) (i : Int) :=
  let a := site (alignment t)
  if i<a then bit (47+(i-a)) else (376:Nat).testBit (i-a).toNat

def plate (t : Nat) (p : Fin t → Bool × Bool) :=
  Quiet.Dock.west t p (mouth t-1) (template t)

/-- Fixed hardware for any set of sources sharing their two strict-past
boundary traces. The incoming ray itself is copied, never synthesized. -/
def connect (x : Row) (t : Nat) (i : Int) : Row :=
  fun j => if j<mouth t-↑t then plate t (Pin.past x t i) j else x (j-shift t i)

variable {x y : Row} {i j : Int} {t u : Nat}

theorem common (h : Pin.past x t i=Pin.past y t i) (l : j<mouth t-↑t) :
    connect x t i j=connect y t i j := by
  rw [connect,connect,if_pos l,if_pos l,h]

private def image (x : Row) (t : Nat) (i : Int) : Row :=
  fun j => if j<mouth t then template t j else run x t (j-shift t i)

private def fitted (x : Row) (t : Nat) (i : Int) :=
  repair (Beam.east x (shift t i)) t (mouth t-1) (image x t i)

private theorem restoreAt (x : Row) (t : Nat) (i : Int) :
    run (fitted x t i) t=image x t i ∧
    ∀u≤t,∀j>mouth t-1-↑t+↑u,run (fitted x t i) u j=
      run (Beam.east x (shift t i)) u j := by
  apply restore
  intro j h
  rw [image,if_neg (by omega),Beam.translate]

private theorem upper (x : Row) (t : Nat) (i : Int) (u : Nat) (j : Int)
    (l : mouth t-↑t+↑u≤j) :
    run (fitted x t i) u j=run x u (j-shift t i) := by
  induction u generalizing j with
  | zero => exact (restoreAt x t i).2 0 (by omega) j (by omega)
  | succ u ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      show j-1-shift t i=j-shift t i-1 by omega,
      show j+1-shift t i=j-shift t i+1 by omega]

private theorem reconstruction (x : Row) (t : Nat) (i : Int) :
    connect x t i=fitted x t i := by
  funext j
  rw [connect]
  split
  next l =>
    apply Quiet.Dock.solve
    · intro s b
      rw [(restoreAt ..).1,image,if_pos (by omega)]
    · intro s
      simp only [Pin.past,Beam.past,Int.sub_add_cancel]
      rw [upper _ _ _ _ _ (by omega),upper _ _ _ _ _ (by omega),
        show mouth t-↑t+↑s.val-shift t i=i-↑t+↑s.val by unfold shift; omega,
        show mouth t-↑t+↑s.val+1-shift t i=i-↑t+↑s.val+1 by unfold shift; omega]
    omega
  next l => exact (upper x t i 0 j (by omega)).symm

theorem ray (x : Row) (t : Nat) (i : Int) (u : Nat) (j : Int) (l : i-↑t≤j-↑u) :
    run (connect x t i) u (j+shift t i)=run x u j := by
  rw [reconstruction,upper _ _ _ _ _ (by unfold shift;omega),Int.add_sub_cancel]

theorem incoming (x : Row) (t : Nat) (i : Int) :
    run (connect x t i) t (mouth t)=run x t i := by
  have h := ray x t i t i (Int.le_refl _)
  rwa [show i+shift t i=mouth t by unfold shift; omega] at h

theorem held (x : Row) (t : Nat) (i : Int) :
    Ready (run (connect x t i) t) (site (alignment t)) := by
  rw [reconstruction,(restoreAt ..).1]
  constructor
  · intro j h
    rw [image,if_pos (by unfold mouth;omega),template,if_pos h]
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases h : k<12
  · rw [Center.word_bit _ _ h,image,if_pos (by unfold mouth;omega),template,
        if_neg (by omega),show (site (alignment t)+↑k-site (alignment t)).toNat=k by omega]
  have r := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt h)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) r),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 376<2^12) r)]

theorem history (h : Ready (run x t) (site (alignment t))) (l : u≤t) :
    Base (run x u) 13 (51+39*↑u) := by
  have r : Base (run (run x u) (t-u)) (site (alignment t)) 47 := by
    rw [←run_add,Nat.add_sub_of_le l]; exact h.1
  have g := Back.past r
  obtain ⟨b,c,_⟩ := fit t
  intro j a
  rw [g j (by omega)]
  apply same
  unfold site at *
  omega

theorem exterior (x : Row) (t : Nat) (i j : Int) (h : j<13) :
    connect x t i j=bit (38+j) := by
  have q := history (held x t i) (Nat.zero_le t) j h
  rwa [run,show 51+39*↑(0:Nat)+(j-13)=38+j by omega] at q

theorem triggered (h : Ready (run x t) (site (alignment t))) :
    Armed x (site 0) ∧ first x (t+date (alignment t)+2) := by
  constructor
  · have z : Base x 13 51 := history h (Nat.zero_le _)
    rw [show site 0=9 by decide]
    refine ⟨fun j l => ?_,?_⟩
    · rw [z j (by omega),show 47+(j-9)=51+(j-13) by omega]
    rw [word,word,word,word,word,z _ (by decide),z _ (by decide),z _ (by decide),z _ (by decide)]
    decide
  rw [show t+date (alignment t)+2=t+(29+26*alignment t) by unfold date; omega]
  exact h.first.shift fun _ l => (history h (Nat.le_of_lt l)).quiet (by decide) (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Twin
