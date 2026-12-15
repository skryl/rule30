import Rule30.WatchHeadCanalAnthemEdit
import Rule30.CompassBellApertureSevenSoundPortVertical

/-! Site zero alone reads a real mark. The test has no strobe,
counter or knowledge of the distance to the sender. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem
open Watched.Control.Seven.Edge Sound
open Sound.Port.Vertical (three two)

def low3 (y : Nat → Row) (t : Nat) :=
  2≤t ∧ y (t-2) 0=false ∧ y (t-1) 0=false ∧ y t 0=false
def low2 (y : Nat → Row) (t : Nat) :=
  9≤t ∧ y (t-9) 0=false ∧ y t 0=false

variable {n t : Nat} {y : Nat → Row} {u : Choices}

private theorem column {x : Row} {i : Nat} (h : face x=beat i) : x 0=clock i :=
  congrArg (fun z => z.2.2.2) h

theorem clockMiss (a : ∀i≤t,face (y i)=beat (i+n)) : ¬low3 y t ∧ ¬low2 y t := by
  have e : ∀i : Fin 13,
      ¬(clock i.val=false ∧ clock (i.val+1)=false ∧ clock (i.val+2)=false) ∧
      ¬(clock i.val=false ∧ clock (i.val+9)=false) := by decide +kernel
  constructor
  · rintro ⟨l,b,c,d⟩
    rw [column (a _ (by omega))] at b c d
    have p := (e ⟨(t-2+n)%13,by omega⟩).1
    simp only [clock,Nat.mod_mod,show ((t-2+n)%13+1)%13=(t-1+n)%13 by omega,
      show ((t-2+n)%13+2)%13=(t+n)%13 by omega] at p
    exact p ⟨b,c,d⟩
  rintro ⟨l,b,c⟩
  rw [column (a _ (by omega))] at b c
  have p := (e ⟨(t-9+n)%13,by omega⟩).2
  simp only [clock,Nat.mod_mod,show ((t-9+n)%13+9)%13=(t+n)%13 by omega] at p
  exact p ⟨b,c⟩

theorem verticalAt (date : (t+n)%13=12) (h : Prime.Wire.Broken n y t) :
    Port.Vertical.first (low3 y) t ∧ Port.Vertical.first (low2 y) t := by
  have z : y t 0=false := congrArg (fun a => a.2.2.2) h.actual
  have l := h.delay
  have m : ∀i<t,¬low3 y i ∧ ¬low2 y i :=
    fun i v => clockMiss (fun j p => h.before j (by omega))
  refine ⟨⟨⟨by omega,?_,?_,z⟩,fun i v => (m i v).1⟩,⟨⟨by omega,?_,z⟩,fun i v => (m i v).2⟩⟩
  · rw [column (h.before _ (by omega)),clock,show (t-2+n)%13=10 by omega];rfl
  · rw [column (h.before _ (by omega)),clock,show (t-1+n)%13=11 by omega];rfl
  · rw [column (h.before _ (by omega)),clock,show (t-9+n)%13=3 by omega];rfl

theorem vertical (h : Prime.Wire.Broken n y (stamp n+1)) :
    Port.Vertical.first (low3 y) (stamp n+1) ∧ Port.Vertical.first (low2 y) (stamp n+1) :=
  verticalAt (by unfold stamp;omega) h

theorem Free.verdict (g : Free n u y) :
    ((∃i,low3 y i) ↔ u=allHigh) ∧ ((∃i,low2 y i) ↔ u=allHigh) := by
  by_cases a : u=allHigh
  · have z := vertical (g.broken a)
    exact ⟨iff_of_true ⟨_,z.1.1⟩ a,iff_of_true ⟨_,z.2.1⟩ a⟩
  have z (i : Nat) := clockMiss (t:=i) (fun j _ => g.silent a j)
  exact ⟨iff_of_false (fun ⟨i,e⟩ => (z i).1 e) a,
    iff_of_false (fun ⟨i,e⟩ => (z i).2 e) a⟩

theorem result (n : Nat) (a : Bool) :
    let x := board n a
    ((∃i,three x i) ↔ marked a) ∧ ((∃i,two x i) ↔ marked a) ∧
    (alarmBit.eventually x ↔ marked a) ∧ (Failed x ↔ marked a) ∧
    (Binary.Report (sender n a) shape 1 1 0 ↔ marked a) := by
  have h := (standard n (real a)).verdict
  have v := decision n (real a)
  have r : real a=allHigh ↔ a=true := by cases a <;> decide
  rw [ordinary,r] at h v
  rw [tag]
  exact ⟨h.1,h.2,v.1,v.2,start n a⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem
