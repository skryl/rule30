import Rule30.QueueDialLadderClock

/-! The second literal bit selects the pin. Counting the ones
recovers the depth without iterating the cyclic-tag program. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ladder
open Compass.Pulse (Word)
set_option maxRecDepth 4096

def select (w : Word) := w[1]?.getD false
def index (w : Word) := Nat.log2 (w.count true+(select w).toNat)-1-(select w).toNat
def choose (w : Word) := setup (index w)
def build (f : Word → Copper.Loop.Setup) : Encoding where
  left := Tower.Sentry.Canal.wall
  right := ⟨[false],by decide⟩
  start w := Copper.Flag.edge (f w)+1
  data w := List.ofFn fun i : Fin (Copper.Flag.width (f w)) =>
    Copper.Flag.start (f w) (select w) (Copper.Flag.edge (f w)+1+↑i.val)

theorem assembled (f : Word → Copper.Loop.Setup) (w : Word) :
    (build f).row w=Copper.Flag.start (f w) (select w) := by
  funext i
  rw [Encoding.row]
  dsimp only [build]
  by_cases h : i≤Copper.Flag.edge (f w)
  · rw [if_pos (by omega),Tower.Sentry.Canal.wall_read]
    have z := Copper.Flag.phaseZero (f w) (select w) (Copper.Flag.edge (f w)+1-i-1).toNat
    rw [show Copper.Flag.edge (f w)-↑(Copper.Flag.edge (f w)+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show Copper.Flag.edge (f w)+1+↑(i-(Copper.Flag.edge (f w)+1)).toNat=i by omega]
  rename_i a
  simp only [List.length_ofFn,Copper.Flag.width] at a
  rw [Copper.Flag.support (f w) (select w) i (by omega)]
  simp [Period.read]

def encoding := build choose

variable (n : Nat) (b : Bool)

theorem mass : (u n).count true+1=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [u,List.count_append,List.count_append,show pair.count true=1 from rfl,Nat.pow_succ]
    omega

theorem leading : ∃ v : Word, u (n+1)=false::true::v := by
  induction n with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    obtain ⟨v,h⟩ := ih
    rw [u,h]
    exact ⟨_,rfl⟩

theorem readInput : select (tape n b)=b := by
  cases b
  · have l : 2≤gap (n+1) := by rw [gap,growth];omega
    rw [tape,pad,if_neg (by decide),
      show gap (n+1)=gap (n+1)-2+1+1 by omega,List.replicate_succ,List.replicate_succ]
    rfl
  obtain ⟨v,h⟩ := leading n
  rw [tape,seed,h]
  rfl

theorem indexInput : index (tape n b)=n := by
  have h : (tape n b).count true+b.toNat=2^(n+1+b.toNat) := by
    have g := mass (n+1)
    cases b <;> simp [tape,seed,pair,List.count_replicate,Nat.pow_succ] <;>
      rw [Nat.pow_succ] at g <;> omega
  rw [index,readInput,h,Nat.log2_two_pow]
  omega

theorem installed : encoding.row (tape n b)=Copper.Flag.start (setup n) b := by
  rw [encoding,assembled,choose,indexInput,readInput]

theorem oneCell (i : Int) :
    encoding.row (tape n false) i=
      (encoding.row (tape n true) i ^^ decide (i=Copper.Flag.pin (setup n))) := by
  rw [installed,installed,Copper.Flag.oneCell]

theorem bit : encoding.row (tape n b) (Copper.Flag.pin (setup n))=b := by
  rw [installed,Copper.Flag.initial]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ladder
