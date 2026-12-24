import Rule30.QueueDialBeaconSignal

/-! Use half the initial rear span as the physical delay. The
remaining preparation time is nonnegative for every word. Empty
input gives an immediate trigger. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Beacon
open Pulse (Word)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 650000

def delay (w : Word) := 2^(3*w.length)/2
def seed (w : Word) := prepare w (delay w)

theorem expansion (b : Bool) (w : Word) : delay (b::w)=4*2^(3*w.length) := by
  rw [delay,List.length_cons,Nat.mul_succ,Nat.pow_add _ _ 3,show 2^3=8 from rfl];omega

theorem doubles (w : Word) (g : w≠[]) : 2*delay w=2^(3*w.length) := by
  cases w with
  | nil => contradiction
  | cons b w =>
    rw [expansion,List.length_cons,Nat.mul_succ,Nat.pow_add _ _ 3,show 2^3=8 from rfl];omega

theorem fits (w : Word) : delay w≤body w := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [expansion,body]
    by_cases g : w=[]
    · subst w;simp [body]
    have := doubles w g;omega

theorem empty (w : Word) : delay w=0 ↔ w=[] := by
  cases w with
  | nil => decide
  | cons b w =>
    rw [expansion]
    have := Nat.two_pow_pos (3*w.length)
    exact iff_of_false (by omega) (by simp)

theorem size (w : Word) : 2*(body w-delay w)+1≤2^(3*w.length) := by
  by_cases h : w=[]
  · subst w;decide
  have := doubles w h
  have := bounded w;omega

def blank : Period := ⟨[false],by decide⟩
def west (w : Word) : Int := -2*↑(body w-delay w)-↑(delay w)

def code : Encoding where
  left := blank
  right := blank
  start := west
  data w := List.ofFn fun i : Fin (2*(body w-delay w)+1) => seed w (west w+↑i.val)

theorem encoded (w : Word) : code.row w=seed w := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · next g =>
    rw [seed,prepare,(Pin.west _).2 _ (by unfold west at g;omega)]
    simp [blank,Period.read]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1;omega
  next h =>
    rw [List.length_ofFn] at h
    have g : 0<i+↑(delay w) := by unfold west at h;omega
    rw [seed,prepare,Pin.east _ _ (by omega),Pin.single,decide_eq_false (by omega)]
    simp [blank,Period.read]

theorem starts (w : Word) (t : Nat) : trigger (code.row w) t ↔ t=delay w := by
  rw [encoded];exact first ..

theorem ready (w : Word) : run (code.row w) (delay w)=Pin.seed w := by
  rw [encoded];exact opens _ _ (fits w)

theorem injective {u v : Word} (e : code.row u=code.row v) : u=v := by
  have h := (starts u _).mpr rfl
  rw [e,starts] at h
  apply Pin.injective
  rw [←ready,←ready,e,h]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Beacon
