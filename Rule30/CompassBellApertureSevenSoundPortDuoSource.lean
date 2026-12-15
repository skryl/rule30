import Rule30.CompassBellApertureSevenSoundPortLive
import Rule30.WatchHeadCanalForkVeto
import Rule30.ForwardLoomGlassEdit

/-!
A four-input source with two different times to emptiness and
a common productive cycle on the other two tapes.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Duo

def program : CTS.Program := ⟨2,by decide,fun i=>if i.val=0 then [false] else [true,true]⟩
def tape (a b : Bool) := if b then [a,true] else [a]
def initial (a b : Bool) := CTS.initial program (tape a b)
def source (a b : Bool) := iterateSource CTS.next (initial a b)
def halts (a b : Bool) := Halts CTS.next CTS.halted (initial a b)
def index (a : Bool) := if a then 2 else 1
def strobe (a : Bool) := if a then 57 else 3
def time (a : Bool) := 2*strobe a
def enter (a : Bool) := if a then 0 else 2
def loop := initial true true

private theorem after (s : CTS.Config program) (n k : Nat) :
    iterateSource CTS.next s (n+k)=iterateSource CTS.next (iterateSource CTS.next s n) k := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih =>
    rw [Nat.succ_add,iterateSource]
    exact ih _

theorem cyclic (a : Bool) (n : Nat) : source a true (enter a+12*n)=loop := by
  induction n with
  | zero => cases a <;> rfl
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,source,after]
    rw [source] at ih
    rw [ih];rfl

theorem nonempty (a : Bool) (i : Nat) : ¬CTS.halted (source a true i) := by
  by_cases l : i<enter a
  · cases a <;> simp [enter] at l
    obtain rfl|rfl : i=0 ∨ i=1 := by omega
    all_goals rintro ⟨⟩
  let k := (i-enter a)/12
  let r := (i-enter a)%12
  have u : ∀r : Fin 12,(iterateSource CTS.next loop r.val).tape≠[] := by decide +kernel
  have e := cyclic a k
  rw [source] at e
  rw [show i=enter a+12*k+r by unfold k r;omega,source,after,e]
  exact u ⟨r,by unfold r;omega⟩

theorem productive (a : Bool) (n : Nat) :
    ∃ i, n≤i ∧ source a true i=loop ∧
      (source a true (i+1)).tape=[true,false] ∧
      (source a true (i+2)).tape=[false,true,true] := by
  have h := cyclic a n
  refine ⟨enter a+12*n,by omega,h,?_⟩
  rw [source] at h
  rw [source,after,after (initial a true) _ 2,h]
  exact ⟨rfl,rfl⟩

theorem exhaustion (a : Bool) :
    (∀i, i<index a → ¬CTS.halted (source a false i)) ∧ CTS.halted (source a false (index a)) := by
  constructor
  · intro i hi
    cases a <;> simp [index] at hi
    · obtain rfl : i=0 := by omega
      rintro ⟨⟩
    obtain rfl|rfl : i=0 ∨ i=1 := by omega
    all_goals rintro ⟨⟩
  cases a <;> rfl

theorem decision (a b : Bool) : halts a b ↔ b=false := by
  cases b
  · exact ⟨fun _=>rfl,fun _=>⟨_,(exhaustion a).2⟩⟩
  exact ⟨fun ⟨i,h⟩=>False.elim (nonempty a i h),by simp⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Duo
