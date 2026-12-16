import Rule30.QueueDialInstall

/-! At any prepared contact, irrespective of the rank and time,
the same site-zero guard reports the high. Switching the contact
on a diagnostic copy switches the entire rest of the orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Crossing
open Tower.Sentry.Canal
open Tower.Sentry.Canal.Edge (source block)
open Watched.Control.Seven.Edge.Sound
open Port.Vertical (three)
open Compass.Pulse (Word)

def pairDate (t : Nat) := t+(31+129*(t+7))
def report (t : Nat) := pairDate t+1
def read (x : Row) := ∃ t,three x t

variable (j t : Nat) (v : Bool) (l : 580≤j)
include l

theorem dispatch : Watched.Control.First (setup j t true) (pairDate t) := by
  have q := (gate (stationAt j t l) (t+7)).1
  change First (targetRow j t true) (bank t-41*↑(t+7:Nat)) (31+129*(t+7)) at q
  rw [show bank t-41*↑(t+7:Nat)=0 by unfold bank Latch.origin Latch.distance Tower.Sentry.Canal.site;omega,
    ←arrive] at q
  refine ⟨(atZero _).mpr (by rw [pairDate,run_add];exact q.1),?_⟩
  intro i hi
  by_cases a : i≤t
  · exact noEarly j t true l _ a
  rw [show i=t+(i-t) by omega,run_add,atZero]
  exact q.2 _ (by unfold pairDate at hi;omega)

theorem shielded : ¬Watched.alarm.eventually (setup j t false) := by
  rintro ⟨i,h⟩
  by_cases a : i≤t
  · exact noEarly j t false l _ a h
  rw [show i=t+(i-t) by omega,run_add,arrive,atRest j t l,rest,Latch.move,atZero] at h
  have e := (block (time j+(i-t))).far (t+6+link j)
  rw [run_add] at e
  have g : -shift j t=0-41*↑(t+6+link j+1:Nat) := by
    unfold shift bank Latch.origin Latch.distance Tower.Sentry.Canal.site base
    omega
  rw [hit,Latch.translate,Latch.translate,show 0-shift j t= -shift j t by omega,
    show 0+1-shift j t= -shift j t+1 by omega,g] at h
  exact e h

theorem firstThree : Port.Vertical.first (three (setup j t true)) (report t) := by
  have e : pairDate t%13=11 := by unfold pairDate;omega
  have f := failure (westAt j t true l) (dispatch j t l) e (by unfold pairDate;omega)
  exact (Port.Vertical.missing f (by omega)).1

theorem noThree (i : Nat) : ¬three (setup j t false) i :=
  (Port.Vertical.quietColumn
    (Watched.Control.Seven.Edge.Sound.quiet (westAt j t false l) (shielded j t l)) i).1

theorem verdict : read (setup j t v) ↔ v=true := by
  cases v
  · exact iff_of_false (fun ⟨i,h⟩ => noThree j t l i h) (by decide)
  exact iff_of_true ⟨_,(firstThree j t l).1⟩ rfl

/-- This is an intervention on a copy at the selected rank and
date. It does not run on the ordinary trajectories. -/
def changeAt (j t : Nat) (v w : Bool) (i : Nat) :=
  if i<t then column (setup j t v) i else
  column (Tower.trial (run (setup j t v) t) (bank t+6) w) (i-t)

theorem changeTrace (w : Bool) (i : Nat) :
    changeAt j t v w i=column (setup j t w) i := by
  by_cases h : i<t
  · have a (y : Bool) : Watched.Control.Seven.Edge.Sound.Quiet (setup j t y) i :=
      fun k r => noEarly j t y l k (by omega)
    rw [changeAt,if_pos h,column,column,((a v).lower (westAt j t v l)).current,
      ((a w).lower (westAt j t w l)).current]
  have p : Tower.trial (run (setup j t v) t) (bank t+6) w=run (setup j t w) t := by
    rw [arrive,arrive]
    funext r
    by_cases e : r=bank t+6 <;> simp [Tower.trial,targetRow,e]
  rw [changeAt,if_neg h,p,column,column,←run_add,show t+(i-t)=i by omega]

theorem intervention (w : Bool) :
    (∃i,triple (changeAt j t v w) i) ↔ w=true := by
  rw [funext (changeTrace j t v l w),←verdict j t w l]
  constructor
  · rintro ⟨i,s,rfl,a,b,c⟩
    exact ⟨s+2,by omega,by rw [show s+2-2=s by omega];exact a,
      by rw [show s+2-1=s+1 by omega];exact b,c⟩
  rintro ⟨i,h,a,b,c⟩
  exact ⟨i,i-2,by omega,a,by rw [show i-2+1=i-1 by omega];exact b,
    by rw [show i-2+2=i by omega];exact c⟩

omit l
def bits (j t : Nat) (v : Bool) :=
  List.ofFn fun i : Fin (roof j t-↑t).toNat => setup j t v (1+↑i.val)

def encodeBy (rank date : Word → Nat) (value : Word → Bool) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := 1
  data w := bits (rank w) (date w) (value w)

theorem placedAt (rank date : Word → Nat) (value : Word → Bool) (w : Word)
    (h : 580≤rank w) :
    (encodeBy rank date value).row w=setup (rank w) (date w) (value w) := by
  funext i
  rw [Encoding.row]
  dsimp only [encodeBy]
  split
  · rename_i e
    rw [wall_read]
    have a := westAt _ (date w) (value w) h (1-i-1).toNat
    rw [show 0-↑(1-i-1).toNat=i by omega] at a
    exact a.symm
  rename_i e
  split
  · simp only [bits,List.get_eq_getElem,List.getElem_ofFn,show 1+↑(i-1).toNat=i by omega]
  rename_i g
  simp only [bits,List.length_ofFn] at g
  have p : ∀ k>roof (rank w) (date w)-↑(date w),setup (rank w) (date w) (value w) k=false := by
    intro k hk
    let a := roof (rank w) (date w)-↑(date w)
    obtain ⟨r,eq⟩ : ∃r:Nat,k=a+↑r := ⟨(k-a).toNat,by unfold a;omega⟩
    have hr : 1≤r := by unfold a at eq;omega
    rw [eq]
    exact (header _ _ _ r).trans (Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt hr Nat.lt_two_pow_self))
  rw [p _ (by omega)]
  simp [Period.read]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Crossing
