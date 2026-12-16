import Rule30.TrackLyricWestCM

/-! Exact first one per sufficiently late enabled band on every input,
including genuine looping counter machines. Arming from these contacts
alone would be unsound. We also identify the exact moving snapshot that
the first high witnesses, without any command number as input. -/
namespace Rule30.TrackLyric.West
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1150

def date (p : CTS.Program) (w : Word) (n : Nat) := age p n-Queue.stamp p w
def sees (p : CTS.Program) (x : Row) (n t : Nat) :=
  band (t/period p) n ∧ bit p x t=true
def first (p : CTS.Program) (x : Row) (n t : Nat) :=
  sees p x n t ∧ ∀s,s<t → ¬sees p x n s

variable {p : CTS.Program} {w : Word} {t n : Nat}

theorem ready (p : CTS.Program) (l : w.length≤n) :
    Queue.stamp p w+date p w n=age p n := by
  have h := Nat.le_trans (size w) (Nat.pow_le_pow_right (by decide : 0<8) l)
  have r : Queue.stamp p w≤age p n := by
    rw [Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul,age,←period]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by unfold target;omega)) _
  exact Nat.add_sub_of_le r

theorem firstAt (l : w.length≤n) (z : n%8=0) (e : Queue.stamp p w+t=age p n) :
    first p ((Queue.code p).row w) n t := by
  obtain ⟨r,b,c⟩ := arrival l z e
  constructor
  · unfold armed at b
    rw [r] at b
    exact ⟨⟨b.1,b.2.1⟩,c⟩
  rintro s a ⟨h,d⟩
  have u := (passed d).2
  rw [decoded h] at u
  omega

theorem firstIff (l : w.length≤n) (z : n%8=0) :
    first p ((Queue.code p).row w) n t ↔ Queue.stamp p w+t=age p n := by
  refine ⟨fun a => ?_,firstAt l z⟩
  have e := ready p l
  have b := firstAt l z e
  rcases Nat.lt_trichotomy t (date p w n) with h|h|h
  · exact False.elim (b.2 _ h a.1)
  · rwa [h]
  exact False.elim (a.2 _ h b.1)

theorem snapshot (e : Queue.stamp p w+t=age p n) :
    Ruler.frame ((Queue.code p).row w) t=Queue.install p (3*n) seed := by
  rw [Queue.encoded,Queue.prepared,←Ruler.add,e,Queue.install,Queue.Panel.deck,
    (Queue.panel p).fromSeed,launch,start]
  rfl

theorem long (s : sees p ((Queue.code p).row w) n t) : n≤t := by
  have h : n<8^n :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide : 2≤8) _)
  have r := s.1.1
  have d := Nat.div_le_self t (period p)
  omega

theorem falseAt (m : Nat) (l : (Rays.tape m).length≤n) (z : n%8=0) :
    let p := Latch.Fixed.program
    let x := Rays.board m
    let t := date p (Rays.tape m) n
    ¬Two.CM.Terminates Two.CM.example3 ⟨0,0,m⟩ ∧ n≤t ∧
      first p x n t ∧ Ruler.frame x t=Queue.install p (3*n) seed ∧ ¬authorized x t := by
  have r := ready Latch.Fixed.program l
  have a := firstAt l z r
  have d : ¬Two.CM.Terminates Two.CM.example3 ⟨0,0,m⟩ :=
    fun e => Nat.lt_irrefl 0 ((Two.CM.example3_result 0 m).mp e)
  refine ⟨d,long a.1,a,snapshot r,?_⟩
  intro h
  exact d ((cm2 _ _ 0).mp ⟨_,Nat.zero_le _,h,a.1.2⟩)

theorem repeated (m cut : Nat) :
    ∃t,cut≤t ∧ observes (Rays.board m) t ∧ ¬authorized (Rays.board m) t := by
  let n := ((Rays.tape m).length+cut)*8
  have h := falseAt (n:=n) m (by unfold n;omega) (by unfold n;omega)
  exact ⟨_,Nat.le_trans (by unfold n;omega : cut≤n) h.2.1,h.2.2.1.1.2,h.2.2.2.2⟩

end Rule30.TrackLyric.West
