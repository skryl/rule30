import Rule30.QueueVetoSwellSource

/-! Each step raises a signed score by at least one. This proves
growth for every live continuation, even after changes to the generated
pair, leaving the program itself fixed. -/
namespace Rule30.QueueVeto.Swell
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Ridge (charge addCharge)

def reward (a b : Bool) : Nat → Int
  | 0 => charge [a,b]
  | 1 => -1
  | 2 => 1
  | 4 => 0
  | _ => 2

variable (a b : Bool) (p q : Bool)

theorem rule (j : Fin 11) :
    charge ((program a b).rules j)=reward a b j.val := by
  obtain ⟨_|_|_|_|_|_|_|_|_|_|_|k,h⟩ := j <;> first | rfl | omega

theorem payment : ∀a b h,∀j : Fin 11,
    bias j.val+1 ≤ bias ((j.val+1)%11) + 11*(if h=true then reward a b j.val-1 else 1) :=
  by decide +kernel

theorem gain (s : CTS.Config (program a b)) (h : s.tape≠[]) :
    score s+1≤score (CTS.next s) := by
  cases f : s.tape with
  | nil => contradiction
  | cons d v =>
    have g := payment a b d s.phase
    cases d
    · simp only [score,CTS.next,f,charge,Bool.false_eq_true,if_false] at g ⊢
      change 11*(charge v + -1)+bias s.phase.val+1 ≤ 11*charge v+bias ((s.phase.val+1)%11)
      omega
    simp only [score,CTS.next,f,charge,if_true,addCharge] at g ⊢
    rw [rule]
    change 11*(charge v + 1)+bias s.phase.val+1 ≤
      11*(charge v+reward a b s.phase.val)+bias ((s.phase.val+1)%11)
    omega

theorem rising (s : CTS.Config (program a b)) (h : 0<score s) (n : Nat) :
    score s+↑n≤score (iterateSource CTS.next s n) := by
  induction n generalizing s with
  | zero => simp [iterateSource]
  | succ n ih =>
    have u := upper s
    have g := gain a b s (by intro f;rw [f,List.length_nil] at u;omega)
    have v := ih _ (by omega : 0<score (CTS.next s))
    rw [iterateSource]
    omega

theorem survivors (h : answer p q=false) :
    8≤score (second a b p q) := by
  cases p <;> cases q <;> first | contradiction | change 8≤(8:Int);decide

theorem grows (h : answer p q=false) (n : Nat) :
    n+8≤11*(iterateSource CTS.next (second a b p q) n).tape.length := by
  have g := survivors a b p q h
  have f := rising a b _ (by omega : 0<score (second a b p q)) n
  have z := upper (iterateSource CTS.next (second a b p q) n)
  omega

theorem follow : CTS.next (CTS.next (initial a b))=second a b a b :=
  (generation a b).2.2

theorem liveGrowth (h : answer a b=false) (n : Nat) :
    n+8≤11*(tape a b (n+2)).length := by
  have e := grows a b a b h n
  change n+8≤11*(iterateSource CTS.next (initial a b) (n+2)).tape.length
  rw [iterateSource,iterateSource,follow]
  exact e

theorem continuation :
    Halts CTS.next CTS.halted (second a b p q) ↔ answer p q=true := by
  constructor
  · rintro ⟨n,v⟩
    cases h : answer p q
    · have g := grows a b p q h n
      rw [show (iterateSource CTS.next (second a b p q) n).tape=[] from v,List.length_nil] at g
      omega
    rfl
  intro h
  cases p <;> cases q <;> first | exact ⟨3,rfl⟩ | contradiction

theorem halts : Halts CTS.next CTS.halted (initial a b) ↔ answer a b=true := by
  rw [←continuation a b a b]
  constructor
  · rintro ⟨n,v⟩
    rcases n with _|_|n
    · contradiction
    · contradiction
    rw [iterateSource,iterateSource,follow] at v
    exact ⟨n,v⟩
  rintro ⟨n,v⟩
  exact ⟨n+2,by rw [iterateSource,iterateSource,follow];exact v⟩

end Rule30.QueueVeto.Swell
