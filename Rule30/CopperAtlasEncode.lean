import Rule30.CopperAtlasRelay

/-! The input consists of the two selector bits followed by the original tape. The left and right periodic backgrounds are common to all programs and inputs. -/
namespace Rule30.Copper.Atlas
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move elapsed)
open Duo (active negative)
open Dart (Ray)
set_option maxRecDepth 4096
variable (p : Program) (w : Word)
def A (v : Word) := v[0]?.getD false
def B (v : Word) := v[1]?.getD false
def selected (v : Word) := layout p (v.drop 2) (A v) (B v)
def encoding : Encoding where
  left := Queue.Tower.Sentry.Canal.wall
  right := ⟨[false],by decide⟩
  start w := Dart.first (selected p w) (A w)+1
  data w :=
    let s := selected p w
    let a := A w
    let b := B w
    List.ofFn fun i : Fin (Dart.final s a-Dart.first s a).toNat => s.seed a b (Dart.first s a+1+↑i.val)


theorem assembled (w : Word) :
    (encoding p).row w=(selected p w).seed (A w) (B w) := by
  let s := selected p w
  let a := A w
  let b := B w
  funext i
  rw [Encoding.row]
  dsimp only [encoding]
  by_cases h : i≤Dart.first s a
  · rw [if_pos (show i<Dart.first s a+1 by omega),Queue.Tower.Sentry.Canal.wall_read]
    have z := Dart.left s a b (Dart.first s a+1-i-1).toNat
    rw [show Dart.first s a-↑(Dart.first s a+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (show ¬i<Dart.first s a+1 by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    change s.seed a b (Dart.first s a+1+↑(i-(Dart.first s a+1)).toNat)=s.seed a b i
    rw [show Dart.first s a+1+↑(i-(Dart.first s a+1)).toNat=i by omega]
  rename_i z
  simp only [List.length_ofFn] at z
  change ¬(i-(Dart.first s a+1)).toNat<(Dart.final s a-Dart.first s a).toNat at z
  have r : Dart.final s a<i := by omega
  rw [s.support a b i r];simp [Period.read]


theorem installed (a b : Bool) :
    (encoding p).row (a::b::w)=seed p w a b := by
  rw [assembled];rfl

variable (a b : Bool)

theorem timeZero : time p w a b 0=0 := by
  simp [time,strobe,Queue.Binary.elapsed,state,iterateSource,CTS.initial]

theorem rising (i j : Nat) (l : i<j) (u : live (program p) (input p w a b) j) :
    time p w a b i<time p w a b j :=
  Nat.mul_lt_mul_of_pos_left (Queue.Binary.earlier (table p w a b) rfl u l)
    (Nat.mul_pos (positive p w) (by decide))

theorem timely (e : active a b) :
    time p w a b (stop p w a b)<date p w a b := by
  have l : strobe p w a b (stop p w a b)≤age (stop p w a b) [] := by
    rw [strobe,Queue.Binary.elapsed]
    rw [show (state (program p) (input p w a b) (stop p w a b)).tape=[] from empty p w a b e]
    exact Nat.sub_le ..
  have g : time p w a b (stop p w a b)<links p w a b := by
    have h := Nat.mul_le_mul_left (stride p w) l
    unfold time links;omega
  have z : (layout p w a b).links=links p w a b := rfl
  unfold date Dart.Socket.alarm;omega

end Rule30.Copper.Atlas
