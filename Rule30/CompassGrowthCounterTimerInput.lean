import Rule30.CompassGrowthCounterTimerPulse

/-!
A uniform finite patch for the timer and the stored program. The
timing bit and both schedule parameters precede the ordinary
binary machine record. No future machine states are consulted.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Timer
open Pulse (Word)
open Scale.Fresh (Ready)

variable {k : Nat} (p : Program k) (c : State k) (n t : Nat) (b : Bool)

def row := Fast.Timer.row (program p) (save p c) n t b
def offset := Fast.Timer.origin (program p) (save p c) n t
def defaultBit := Fast.Timer.referenceBit (program p) (save p c) n t

def input : Word :=
  b::Pulse.pack (Four.Signed.digits n) (Pulse.pack (Four.Signed.digits t) (Stored.input p c))

def mount (w : Word) : Window × Nat :=
  let b := w.headD false
  let (j,d) := Pulse.parse w.tail
  let (r,a) := Pulse.parse d
  let n := Watched.pack j
  let t := Watched.pack r
  consult (Watched.pack (Pulse.parse a).1) fun k p =>
    let c := load k (Table.parse (limit k) a)
    (row p c n t b,offset p c n t)

theorem mounted : mount (input p c n t b)=(row p c n t b,offset p c n t) := by
  have y : Watched.pack (Pulse.parse (Stored.input p c)).1=(tag p c.pc).val := by
    rw [Stored.input,Table.input,Pulse.parsed,Tally.digits_eq]
    rfl
  simp only [mount,input,List.headD_cons,List.tail_cons,Pulse.parsed,Tally.digits_eq,y]
  rw [used,Stored.input,Table.parsed,restored]

def encode (f : Word → Window × Nat) : Encoding where
  left := Watched.code.right
  right := Watched.code.right
  start w := ↑(f w).2-(↑(f w).1.bound:Int)
  data w := patch (f w).1

theorem assembled (f : Word → Window × Nat) (w : Word)
    (g : Ready (f w).1.data (-↑(f w).1.bound)) :
    (encode f).row w=Clock.shift (f w).1.data (f w).2 := by
  funext i
  rw [Encoding.row,Clock.shift]
  simp only [encode]
  split
  · rw [g.edge.2 _ (by omega)]
    simp [Watched.code,Period.read]
  dsimp only
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show -↑(f w).1.bound+↑(i-(↑(f w).2-↑(f w).1.bound)).toNat=i-↑(f w).2 by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  rw [g.high _ (by omega)]
  simp [Watched.code,Period.read]

def code := encode mount

theorem support : Ready (row p c n t b).data (-↑(row p c n t b).bound) :=
  (Fast.Timer.shape (program p) (save p c) n t b).1

theorem top : Clock.Top (row p c n t b).data := by
  have u := (Fast.Timer.regular (program p) (save p c) n t).synced.2
  have g : Clock.Top (Fast.Timer.base (program p) (save p c) n t).data := by
    rw [u];exact Clock.one.after _
  have r := (Fast.Timer.room (program p) (save p c) n t).2
  have e := (Fast.Timer.shape (program p) (save p c) n t b).2.2.2.1
  exact ⟨(e _ r).trans g.1,(support p c n t b).high⟩

theorem prepare : code.row (input p c n t b)=Clock.shift (row p c n t b).data (offset p c n t) := by
  let w := input p c n t b
  have g : Ready (mount w).1.data (-↑(mount w).1.bound) := by
    unfold w
    rw [mounted]
    exact support p c n t b
  rw [code,assembled mount _ g,mounted]

theorem detector :
    let x := code.row (input p c n t b)
    (∀ i<t, ¬Fast.Timer.detector.fires (run x i)) ∧
      run x t 0=b ∧ (Fast.Timer.detector.fires (run x t) ↔ b=true) := by
  rw [prepare]
  exact Fast.Timer.pulse (program p) (save p c) n t b

theorem one_site (i : Int) :
    code.row (input p c n t false) i≠code.row (input p c n t true) i ↔ i=↑t := by
  rw [prepare,prepare]
  exact Fast.Timer.one_site (program p) (save p c) n t i

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Timer
