import Rule30.WatchHeadCanalBarsNegative

/-! Every additional active bar changes the index of the first
marked command by fourteen. Its resulting marked tape is identical. -/
namespace Rule30.SparseTag.Square.Bars
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed seed)
open Depth (Walk rounds core)
set_option maxRecDepth 4500

def command (n b h : Nat) :=
  index n+56*b+14*b*(rounds (baseIndex n)+2)+14*h
def addressAt (n b h : Nat) := 3*command n b h
def payloadAt (n b : Nat) := remnant (baseIndex n) b
def label (n b h : Nat) := launch (addressAt n b h) (payloadAt n b)
def indexAt (n : Nat) (xs : Bits) := command n xs.length (highs xs)
def epoch (n : Nat) (xs : Bits) :=
  label n xs.length (highs xs)-launch 0 (input xs (intact n))
def contact (n : Nat) (xs : Bits) := (seed program).P*epoch n xs

variable (n : Nat) (xs : Bits)

theorem initial :
    let k := baseIndex n+1
    Walk (CTS.initial program (input xs (intact n))) (extent n xs.length)
      (stage (tokens xs) (3*k) k) := by
  have p : Pivot.domain n (intact n) := .inl (.inl rfl)
  rw [←sizeInput n xs _ p]
  dsimp only
  rw [expand]
  exact Walk.pass (start (Square.closed n (more n)) xs)

theorem walk :
    Walk (CTS.initial program (input xs (intact n))) (indexAt n xs)
      (atPhase 3 (payloadAt n xs.length)) := by
  have u := ((initial n xs).compose (descent (baseIndex n) _ _ (cool xs)
    (sizeTokens xs))).compose (terminal (baseIndex n) xs.length)
  rw [show indexAt n xs=extent n xs.length+lead (baseIndex n) xs.length (highs xs)+
      (14*(core (baseIndex n)+1)+14*xs.length+3) by
    unfold indexAt command extent lead index
    dsimp only
    rw [Nat.mul_succ (14*xs.length) (rounds (baseIndex n)+1)]
    omega]
  exact u

theorem path : Couple.Path target (input xs (intact n)) (indexAt n xs) :=
  fun j h => ⟨(walk n xs).live (by simp [atPhase,payloadAt,remnant]) j h,(walk n xs).2 j h⟩

theorem generated :
    state program (input xs (intact n)) (indexAt n xs)=atPhase 3 (payloadAt n xs.length) :=
  (walk n xs).1

theorem marked : Mark (state program (input xs (intact n)) (indexAt n xs)) := by
  rw [generated];exact ⟨rfl,rfl⟩

theorem source {w : Bits} (p : Pivot.domain n w) :
    Reaches (CTS.initial program (input xs w)) ↔ w=intact n := by
  constructor
  · exact fun e => Classical.byContradiction fun d => never n xs w p d e
  rintro rfl
  exact ⟨_,marked n xs⟩

theorem steady {w : Bits} (p : Pivot.domain n w) (i : Nat)
    (a : Couple.Path target (input xs w) i) :
    ¬CTS.halted (state program (input xs w) i) := by
  by_cases e : w=intact n
  · subst w
    by_cases h : i<indexAt n xs
    · exact (path n xs).live i h
    by_cases g : i=indexAt n xs
    · rw [g,generated]
      intro u;cases u
    exact False.elim ((a _ (by omega)).2 (marked n xs))
  exact live n xs w p e _

theorem ageEq : epoch n xs=elapsed program (input xs (intact n)) (indexAt n xs) := by
  rw [elapsed,generated];rfl

theorem arrival :
    launch 0 (input xs (intact n))+epoch n xs=label n xs.length (highs xs) := by
  have e := (Focus.Path.reaches (p:=program) (path n xs).live).2
  rw [generated] at e
  rw [ageEq];exact e

theorem bySize : indexAt n xs≤deadline (extent n xs.length) := by
  obtain ⟨i,l,g⟩ := (due (input xs (intact n))).mp ⟨_,marked n xs⟩
  have e : indexAt n xs≤i := Nat.le_of_not_lt fun h => (path n xs i h).2 g
  rw [sizeInput n xs _ (.inl (.inl rfl))] at l
  omega

theorem bound : contact n xs≤Duel.budget (extent n xs.length) := by
  have e := Couple.bounded target (input xs (intact n)) (indexAt n xs)
    (deadline (extent n xs.length)+3) (by have := bySize n xs;omega)
  rw [sizeInput n xs _ (.inl (.inl rfl))] at e
  rw [contact,ageEq]
  exact e

theorem late (b h : Nat) : extent n b+3≤command n b h := by
  simp only [extent,command,index];omega

theorem addressBound (b h : Nat) : 3*extent n b+9≤addressAt n b h := by
  have := late n b h;unfold addressAt;omega

end Rule30.SparseTag.Square.Bars
