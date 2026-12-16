import Rule30.QueueDialCoastProbe

/-! A diagnostic one-cell perturbation at command entry leaves the entire search path unchanged up to the selected pair, and complements both readings of that pair. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coast
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Gauge (rail root)
local notation "H" => Gauge.front
local notation "W" => Gauge.rear
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit
variable (p : CTS.Program) (w : Word) (n : Nat)
def disturbed := Flare.Copy.flip (current p w n) (key p w n)

theorem echo (t : Nat) :
    Rightmost (frame (disturbed p w n) t) (frame (current p w n) t) (key p w n) := by
  apply Ruler.front _ t
  refine ⟨by simp [disturbed,Flare.Copy.flip],?_⟩
  intro i l
  rw [disturbed,Flare.Copy.flip,if_neg (by omega)]

theorem identical (k : Nat) (l : k<stops p w n) :
    before (disturbed p w n) (entry p w n) (H p w n) k=
      before (current p w n) (entry p w n) (H p w n) k ∧
    after (disturbed p w n) (entry p w n) (H p w n) k=
      after (current p w n) (entry p w n) (H p w n) k := by
  have d := stop p w n
  exact ⟨(echo p w n _).2 _ (by omega),(echo p w n _).2 _ (by omega)⟩

theorem reversed :
    let k := stops p w n
    before (disturbed p w n) (entry p w n) (H p w n) k=
      (!before (current p w n) (entry p w n) (H p w n) k) ∧
    after (disturbed p w n) (entry p w n) (H p w n) k=
      (!after (current p w n) (entry p w n) (H p w n) k) := by
  dsimp only [before,after]
  rw [stop]
  exact ⟨Bool.eq_not_of_ne (echo p w n _).1,Bool.eq_not_of_ne (echo p w n _).1⟩

theorem intervention (b : Bool) (v : Word) (y : flow p w n=b::v) (k : Nat) (c : Bool) :
    test (disturbed p w n) (entry p w n) (H p w n) k c ↔ k=stops p w n ∧ c=(!b) := by
  let x := disturbed p w n
  let i := entry p w n
  let h := H p w n
  let d := stops p w n
  have earlier (s : Nat) (l : s<d) : before x i h s=after x i h s := by
    obtain ⟨a,z⟩ := identical p w n s l
    exact a.trans ((clear p w n s l).trans z.symm)
  obtain ⟨a,r⟩ := reversed p w n
  have g : before x i h d≠after x i h d := by
    unfold x i h d;rw [a,r]
    exact fun f => crossed p w n (Bool.not_inj f)
  have f := (found p w n b v y d b).mpr ⟨rfl,rfl⟩
  have e : (before x i h d==rail (i-↑d))=(!b) := by
    unfold x i h d;rw [a,f.2.2.2]
    exact (show ∀u w : Bool, ((!u) == w)=(!(u == w)) by decide) _ _
  constructor
  · rintro ⟨_,m,l,z⟩
    rcases Nat.lt_trichotomy k d with s|s|s
    · exact False.elim (l (earlier _ s))
    · rw [s] at z;exact ⟨s,z.trans e⟩
    exact False.elim (g (m _ s))
  rintro ⟨rfl,rfl⟩
  exact ⟨f.1,earlier,g,e.symm⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coast
