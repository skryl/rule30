import Rule30.CompassBellCrestTempoFieldCarryRondoWave

/-! The last regeneration is visible at absolute sites. The first bad comparison takes place 106 ticks later, with all fifteen other assignments preserving every comparison. -/
namespace Rule30.ForwardLoom.Rondo
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay Stage crossing trace Pulse Off)
open Canal.Chime (Input key)
open Packet (Has)
open Watched.Control.Seven.Edge.Sound.Port (West)

open Canal.Chime (splice)
open Watched.Control.Seven.Edge.Sound (Break face beat normal alarmBit alarmBit_iff)

def Wired (x : Row) (T : Nat) := Lower x 0 0 ∧ Arrival x 41 T ∧ T%13=12
def movie (x : Row) (T : Nat) (w : Input) := splice x (T+24) (modified x 0 T w)

variable {x y : Row} {T s t : Nat} {w : Input}

theorem Wired.first (a : Wired x T) : First x 0 (T+24) :=
  Arrival.first (b:=0) a.2.1

theorem Wired.loss (a : Wired x T) : Break x (T+130) := by
  obtain ⟨g,r⟩ := (Arrival.report (b:=0) a.2.1).1
  exact Watched.Control.Seven.Edge.Sound.failure a.1 ⟨(Canal.atZero _).mpr g,
    fun i l f => r i l ((Canal.atZero _).mp f)⟩ (by have := a.2.2;omega) (by omega)

theorem Wired.flat (a : Wired x T) (l : s≤129)
    (q : Lower y 0 (T+s)) (h : Off y 0) (t : Nat) :
    face (splice x (T+s) y t)=beat t := by
  rw [splice]
  split
  · exact a.loss.before _ (by omega)
  have p (i : Nat) : Lower (run y i) 0 (T+s+i) := by
    induction i with
    | zero => exact q
    | succ i ih => exact ih.next (by simpa using h 0 i)
  exact normal ((p _).phase (by omega))

theorem Wired.ordinary (a : Wired x T) : movie x T key=run x := by
  have b := ((Arrival.switch (b:=0) a.2.1 key).2.1 rfl).1
  funext i
  rw [movie,splice,b]
  split
  · rfl
  rw [←run_add,show T+24+(i-(T+24))=i by omega]

theorem Wired.quiet (a : Wired x T) (h : w≠key) (t : Nat) :
    face (movie x T w t)=beat t := by
  apply a.flat (by decide : 24≤129) _ ((Arrival.switch (b:=0) a.2.1 w).2.2 h)
  rw [modified,run_add]
  have m := applied (b:=0) a.2.1.2 w
  exact ((m.trim (by omega)).copy (Canal.lower _ _ _)).phase (by have := a.2.2;omega)

theorem Wired.controls (a : Wired x T) (v : Input) :
    let y := movie x T v
    (∀t<T+24,y t=run x t) ∧ pins 0 (y (T+24))=v ∧
    ((∃t,alarmBit.fires (y t)) ↔ v=key) ∧
    ((∃t,y (t+13) 0≠y t 0) ↔ v=key) := by
  refine ⟨fun _ l => if_pos l,?_,?_⟩
  · dsimp only
    rw [movie,splice,if_neg (by omega),Nat.sub_self,run,modified]
    exact literal ..
  dsimp only
  by_cases h : v=key
  · rw [h,a.ordinary]
    exact ⟨iff_of_true ⟨_,a.loss.first.1⟩ rfl,iff_of_true a.loss.failed rfl⟩
  refine ⟨iff_of_false ?_ h,iff_of_false ?_ h⟩
  · rintro ⟨i,g⟩
    exact Watched.Control.Seven.Edge.Sound.ordinary _ ((a.quiet h i).symm.trans ((alarmBit_iff _).mp g))
  rintro ⟨i,g⟩
  apply g
  exact congrArg (fun z => z.2.2.2) ((a.quiet h (i+13)).trans
    ((Watched.Control.Seven.Edge.Sound.period i).trans (a.quiet h i).symm))

end Rule30.ForwardLoom.Rondo
