import Rule30.QueueVetoRidgeSource

/-! Each step raises a signed score by at least one. This proves
growth for arbitrary data, even after changes to the generated
pair, leaving the program itself fixed. -/
namespace Rule30.QueueVeto.Ridge
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Race (answer due)

def reward (a b : Bool) : Nat → Int
  | 0 => charge [a,b]
  | 1 | 2 => 1
  | 3 => 896
  | _ => 2

variable (a b : Bool) (w : Word) (p q : Bool)

theorem rule (j : Fin 7) :
    charge ((program a b w).rules j)=reward a b j.val := by
  obtain ⟨_|_|_|_|_|_|_|k,h⟩ := j <;> first | rfl | exact appCharge w | omega

theorem payment : ∀a b h,∀j : Fin 7,
    bias j.val+1 ≤ bias ((j.val+1)%7) + 7*(if h=true then reward a b j.val-1 else 1) :=
  by decide +kernel

theorem gain (s : CTS.Config (program a b w)) (h : s.tape≠[]) :
    score s+1≤score (CTS.next s) := by
  cases f : s.tape with
  | nil => contradiction
  | cons d v =>
    have g := payment a b d s.phase
    cases d
    · simp only [score,CTS.next,f,charge,Bool.false_eq_true,if_false] at g ⊢
      change 7*(charge v + -1)+bias s.phase.val+1 ≤ 7*charge v+bias ((s.phase.val+1)%7)
      omega
    simp only [score,CTS.next,f,charge,if_true,addCharge] at g ⊢
    rw [rule]
    change 7*(charge v + 1)+bias s.phase.val+1 ≤
      7*(charge v+reward a b s.phase.val)+bias ((s.phase.val+1)%7)
    omega

theorem rising (s : CTS.Config (program a b w)) (h : 0<score s) (n : Nat) :
    score s+↑n≤score (iterateSource CTS.next s n) := by
  induction n generalizing s with
  | zero => simp [iterateSource]
  | succ n ih =>
    have u := upper s
    have g := gain a b w s (by intro f;rw [f,List.length_nil] at u;omega)
    have v := ih _ (by omega : 0<score (CTS.next s))
    rw [iterateSource]
    omega

theorem survivors (h : answer p q=false) :
    7≤score (CTS.next (second a b w p q)) := by
  cases p <;> cases q <;> first | contradiction | change 7≤(7:Int);decide | change 7≤(14:Int);decide

theorem grows (h : answer p q=false) (n : Nat) :
    n+7≤7*(iterateSource CTS.next (second a b w p q) (n+1)).tape.length := by
  have g := survivors a b w p q h
  have f := rising a b w _ (by omega : 0<score (CTS.next (second a b w p q))) n
  have z := upper (iterateSource CTS.next (CTS.next (second a b w p q)) n)
  rw [iterateSource]
  omega

theorem follow : CTS.next (CTS.next (initial a b w))=second a b w a b :=
  (generation a b w).2.2

theorem liveGrowth (h : answer a b=false) (n : Nat) :
    n+7≤7*(tape a b w (n+3)).length := by
  have e := grows a b w a b h n
  change n+7≤7*(iterateSource CTS.next (initial a b w) (n+3)).tape.length
  rw [iterateSource,iterateSource,follow]
  exact e

theorem continuation :
    Halts CTS.next CTS.halted (second a b w p q) ↔ answer p q=true := by
  constructor
  · rintro ⟨n,v⟩
    cases h : answer p q
    · cases n with
      | zero => contradiction
      | succ n =>
        have g := grows a b w p q h n
        rw [show (iterateSource CTS.next (second a b w p q) (n+1)).tape=[] from v,
          List.length_nil] at g
        omega
    rfl
  intro h
  cases p <;> cases q <;> first | exact ⟨1,rfl⟩ | contradiction

theorem halts : Halts CTS.next CTS.halted (initial a b w) ↔ answer a b=true := by
  rw [←continuation a b w a b]
  constructor
  · rintro ⟨n,v⟩
    rcases n with _|_|n
    · contradiction
    · contradiction
    rw [iterateSource,iterateSource,follow] at v
    exact ⟨n,v⟩
  rintro ⟨n,v⟩
  exact ⟨n+2,by rw [iterateSource,iterateSource,follow];exact v⟩

end Rule30.QueueVeto.Ridge
