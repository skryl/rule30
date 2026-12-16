import Rule30.QueueDialDrainSignal

/-! For fixed input dimensions, different timing words force
different actual launch times, different physical switches, and
different first alarm times. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Drain
open Corridor (Band)
open Compass.Pulse (Word)

def date (xs ys : Word) := (clock xs ys).P*appointment xs ys
def site (xs ys : Word) := (clock xs ys).tap (rank xs ys+1)+↑(date xs ys)

private theorem position (a : Band) (ys w : Word) (h : ys.length+a.d≤a.room) :
    (sender a ys h w).tap (a.cmd+1)+↑a.T=Corridor.origin a.T a.room-↑a.d := by
  have g := a.ray w 0
  unfold Band.time Band.position at g
  rw [pin]
  omega

theorem shift (xs ys : Word) :
    site xs ys+↑(band xs ys).T+↑(band xs ys).d=
      Corridor.origin (band xs ys).T (band xs ys).room+↑(date xs ys) := by
  have q := position _ _ (input xs ys) (room ys xs)
  rw [site,clock]
  change (sender (band xs ys) ys (room ys xs) (input xs ys)).tap
    ((band xs ys).cmd+1)+_+_+_ = _
  omega

theorem formula (xs ys : Word) (l : Train.ones ys=0) :
    date xs ys+14924*digits xs=1066*latest xs.length ys.length := by
  have h := planned xs ys l
  rw [date,clock,(physical _ _ (room ys xs) _).2]
  omega

private theorem related (xs zs ys : Word) (s : xs.length=zs.length) :
    (band xs ys).T=(band zs ys).T ∧
    (band xs ys).d=(band zs ys).d ∧
    (band xs ys).room+digits zs=(band zs ys).room+digits xs := by
  simp only [Band.T,Band.gap,Band.pick,Band.d,band,layout,s]
  exact ⟨True.intro,True.intro,by omega⟩

theorem distinct (xs zs ys : Word) (l : Train.ones ys=0)
    (s : xs.length=zs.length) (h : xs≠zs) :
    date xs ys≠date zs ys ∧ site xs ys≠site zs ys ∧
    (band xs ys).first≠(band zs ys).first := by
  have d : digits xs≠digits zs := fun e => h (injective _ _ s e)
  have f := formula xs ys l
  rw [s] at f
  have g := formula zs ys l
  obtain ⟨a,b,c⟩ := related xs zs ys s
  have e := shift xs ys
  have j := shift zs ys
  unfold Band.first Corridor.arrival Corridor.origin Corridor.span at *
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Drain
