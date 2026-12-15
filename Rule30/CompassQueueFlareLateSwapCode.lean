import Rule30.CompassQueueFlareLateSwapMove

/-! One fixed pair of periodic tails. The short-input layout
supports the full generated-symbol replacement. For longer input
we keep the two independent taps and suffix scan. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late.Swap
open Pulse (Word)
open ForwardLoom.Switch (Tape)
open CTS (initial next)
open Prefix (alarm)

def width (v : Tape) := (coord v 81-left v).toNat

def short (v : Tape) : Encoding where
  left := Late.machine.left
  right := Late.machine.right
  start _ := left v
  data w := List.ofFn fun i : Fin (width v) => board v w.head? (left v+↑i.val)

variable (v : Tape) (w : Word)

theorem onShort : (short v).row w=board v w.head? := by
  funext i
  rw [Encoding.row]
  dsimp only [short]
  split
  · rename_i h
    rw [plate _ _ _ h]
    simp only [Late.machine,code,encoding,Period.read,List.get_eq_getElem,
      List.getElem_ofFn,List.length_ofFn]
    apply same
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show left v+↑(i-left v).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [blank _ _ _ (by unfold width at h;omega)]
  have z (j : Nat) : Watched.code.right.read j=false := by simp [Watched.code,Period.read]
  exact z _

def choose (w : Word) := if w.length≤1 then short [] else Late.machine

def machine : Encoding where
  left := Late.machine.left
  right := Late.machine.right
  start w := (choose w).start w
  data w := (choose w).data w

theorem placed : machine.row w=(choose w).row w := by
  have l : machine.left=(choose w).left := by unfold choose;split <;> rfl
  have r : machine.right=(choose w).right := by unfold choose;split <;> rfl
  funext i
  rw [Encoding.row,Encoding.row,l,r]
  rfl

theorem small (e : w.length≤1) : machine.row w=board [] w.head? := by
  rw [placed,choose,if_pos e,onShort]

theorem large (e : 1<w.length) : machine.row w=Late.machine.row w := by
  rw [placed,choose,if_neg (by omega)]

def stream := if w.length≤1 then clock [] w.head? else Late.stream w

theorem installed : (stream w).x=machine.row w := by
  rw [stream]
  split
  · rename_i e
    rw [small _ e]
    rfl
  rw [large _ (by omega)]
  exact Late.installed w

theorem equipped : (stream w).Loaded program := by
  unfold stream
  split
  · exact loaded ..
  exact Late.loaded ..

theorem initialAge : (stream w).E=launch 0 w := by
  unfold stream
  match w with
  | [] => rfl
  | [_] => rfl
  | _::_::u => rw [if_neg (by simp)];rfl

theorem period : (stream w).P=2 := by
  unfold stream
  split <;> rfl

theorem observer :
    Halts next target.marked (initial program w) ↔
      ∃ i,(stream w).RawReport [1,0] 1 i 0 :=
  (stream w).rawObserver (p:=target) (equipped w) (initialAge w)

theorem detector :
    Halts next target.marked (initial program w) ↔ alarm.eventually (machine.row w) := by
  by_cases e : w.length≤1
  · rw [language,small w e,detects]
    cases w with
    | nil => decide
    | cons b u =>
      have h : u.length=0 := by rw [List.length_cons] at e;omega
      rw [List.length_eq_zero_iff.mp h]
      cases b <;> decide
  rw [large w (by omega)]
  exact Late.detector wait w

def signal (n : Nat) := if n≤1 then 499 else deadline wait n

theorem positive (h : Halts next target.marked (initial program w)) :
    Flare.first (machine.row w) (signal w.length) := by
  by_cases e : w.length≤1
  · rw [small w e]
    have t := (language w).mp h
    cases w with
    | nil => simp at t
    | cons b u =>
      have f : u=[] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at e;omega)
      subst u
      have g : b=true := by simpa [eq_comm] using t
      subst b
      exact unassisted.1
  rw [large w (by omega),signal,if_neg e]
  exact Late.positive wait w h

def answer : Couple.Answer target where
  w := w
  clock := stream w
  loaded := equipped w
  launched := initialAge w
  sound := by
    intro f
    rw [installed] at f
    exact (observer w).mp ((detector w).mpr f)
  answer := by
    intro f
    have g := (observer w).mpr f
    obtain ⟨i,l,m⟩ := byBound w ((language w).mp g)
    refine ⟨i,signal w.length,?_,?_,?_⟩
    · exact ((stream w).rawMarkedStep (p:=target) (equipped w)
        ((stream w).start (initialAge w)) i).mp m
    · rw [period]
      have a := (estimate w i l).1
      unfold signal
      split
      · rename_i e
        rw [dataTick,wait,if_pos e] at a
        exact Nat.lt_trans a (by decide)
      exact Nat.lt_trans a (estimate w i l).2
    rw [installed]
    exact positive w g

theorem initialized : simulation.Rel (initial program w) (machine.row w) := by
  rw [←installed]
  exact (answer w).initRel

theorem correct :
    Halts next target.marked (initial program w) ↔ alarm.eventually (machine.row w) :=
  simulation.correct (initialized w)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late.Swap
