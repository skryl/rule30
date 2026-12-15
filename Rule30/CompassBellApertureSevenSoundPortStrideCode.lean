import Rule30.CompassBellApertureSevenSoundPortStrideEdit
import Rule30.WatchHeadCanalCode

/-! One finite-input encoding, one stationary detector and a fixed
starting read site. The supported language is ε or (10)^m 1a. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride
open Watched.Control.Seven.Edge

def count (w : List Bool) := w.length / 2
def datum (w : List Bool) := w.getLast?.getD false
def width (k : Nat) := 1066*k+98
def code : Encoding where
  left := Canal.wall
  right := ⟨[false],by decide⟩
  start _ := 1
  data w := List.ofFn fun i : Fin (width (count w)) =>
    install (count w) (count w) (datum w) (1+↑i.val)

def supported (w : List Bool) : Prop :=
  w=[] ∨ ∃m a,w=pairs (m+1) a

theorem datumPair (m : Nat) (a : Bool) : datum (pairs (m+1) a)=a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pairs]
    unfold datum at *
    rw [first] at ih ⊢
    simpa using ih

theorem countPair (m : Nat) (a : Bool) : count (pairs (m+1) a)=m+1 := by
  rw [count,size]
  omega

theorem encoded (w : List Bool) :
    code.row w=install (count w) (count w) (datum w) := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  by_cases h : i≤0
  · rw [if_pos (by omega),wall_read]
    rw [show ((1:Int)-i-1)=(0:Int)-i by omega]
    have u := wall (count w) (count w) (datum w) ((0:Int)-i).toNat
    rwa [show (0:Int)-↑((0:Int)-i).toNat=i by omega,eq_comm] at u
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show (1:Int)+↑(i-1).toNat=i by omega]
  next g =>
    simp only [List.length_ofFn,width] at g
    rw [(input _ _ _).2 i (by unfold lane;omega),setup,lay,if_neg (by unfold lane;omega)]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 0xadb<2^16 by decide)
      (Nat.pow_le_pow_right (by decide) (by unfold lane;omega)))]
    exact (show ∀j,(⟨[false],by decide⟩ : Period).read j=false by intro j;simp [Period.read]) _

theorem parsed {w : List Bool} (h : supported w) :
    CTS.initial program w=whole (count w) (datum w) := by
  rcases h with rfl|⟨m,a,rfl⟩
  · rfl
  rw [countPair,datumPair]
  rfl

theorem start {w : List Bool} (h : supported w) :
    Dark (code.row w) 255 ∧
    Running (CTS.initial program w) (run (code.row w) 255) 0 := by
  rw [encoded,parsed h]
  have e := initial (count w) (count w) (datum w)
  rw [entrance,Int.sub_self] at e
  exact ⟨before _ _ _,e⟩

theorem result {w : List Bool} (h : supported w) :
    Halts CTS.next CTS.halted (CTS.initial program w) ↔
      Sound.alarmBit.eventually (code.row w) := by
  rw [encoded,parsed h]
  exact Stride.exact _ _ _

theorem full {w : List Bool} (h : supported w) (i : Nat) :
    let y := code.row w
    let r := walk y ⟨255,0⟩ i
    Correct (run y r.t) r.b (iterateSource CTS.next (CTS.initial program w) i) :=
  (follow (code.row w) ⟨255,0⟩ (start h).2 i).correct

theorem timed {w : List Bool} (h : supported w) :
    if datum w then Sound.Rings (code.row w)
    else Sound.Break (code.row w) (259+1677*w.length) := by
  rw [encoded]
  rcases h with rfl|⟨m,a,rfl⟩
  · exact firstBreak 0 0
  rw [countPair,datumPair,size]
  cases a
  · rw [show 2*(m+1)=m+1+(m+1) by omega]
    exact firstBreak _ _
  exact (running _ _).1

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stride
