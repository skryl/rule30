import Rule30.QueueVetoSurfSource

/-! Appending the coded payload changes neither the charge nor
the termination criterion, including on altered head pairs. -/
namespace Rule30.QueueVeto.Surf
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Swell (answer due)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Ridge (charge addCharge)
open Swell (score upper bias payment reward)

variable (a b : Bool) (w : Word) (p q : Bool)

theorem gain (s : CTS.Config (program a b w)) (h : s.tape≠[]) :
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
    8≤score (second a b w p q) := by
  cases p <;> cases q <;> first | contradiction | change 8≤(8:Int);decide

theorem grows (h : answer p q=false) (n : Nat) :
    n+8≤11*(iterateSource CTS.next (second a b w p q) n).tape.length := by
  have g := survivors a b w p q h
  have f := rising a b w _ (by omega : 0<score (second a b w p q)) n
  have z := upper (iterateSource CTS.next (second a b w p q) n)
  omega

theorem follow : CTS.next (CTS.next (initial a b w))=second a b w a b :=
  (generation a b w).2.2

theorem liveGrowth (h : answer a b=false) (n : Nat) :
    n+8≤11*(tape a b w (n+2)).length := by
  have e := grows a b w a b h n
  change n+8≤11*(iterateSource CTS.next (initial a b w) (n+2)).tape.length
  rw [iterateSource,iterateSource,follow]
  exact e

theorem continuation :
    Halts CTS.next CTS.halted (second a b w p q) ↔ answer p q=true := by
  constructor
  · rintro ⟨n,v⟩
    cases h : answer p q
    · have g := grows a b w p q h n
      rw [show (iterateSource CTS.next (second a b w p q) n).tape=[] from v,List.length_nil] at g
      omega
    rfl
  intro h
  cases p <;> cases q <;> first | exact ⟨3,rfl⟩ | contradiction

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

theorem live (h : answer a b=false) (k : Nat) : tape a b w k≠[] := by
  intro z
  exact Bool.false_ne_true (h.symm.trans ((halts a b w).mp ⟨k,z⟩))

end Rule30.QueueVeto.Surf
