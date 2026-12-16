import Rule30.CopperChimePhase

/-! At genuine openings one fixed test suffices on ordinary physical ticks. The test knows no strobe period, rank, subphase, input, or target. The selection of genuine openings is a separate obligation. -/
namespace Rule30.Copper.Chime
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add Tape Cell plain train)
open Plan (Target)
set_option maxRecDepth 4096
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move)
open Repetition
variable (p : Target) (w : Word)
def elapsed (i : Nat) := Queue.Binary.elapsed (program p) (input w) i
def socket (i : Nat) : Socket := ⟨program p,i,elapsed p w i,1677*(elapsed p w i+1)⟩
def station (i : Nat) := (socket p w i).tick
def aligned (t : Nat) := 0<t ∧ t%13=0

theorem prefixLive (i : Nat) (h : tape p w i≠[]) :
    live (program p) (input w) (i+1) := by
  intro j l e
  have z : halted (current p w j) := e
  apply h
  rw [tape,show i=j+(i-j) by omega,transition,Siren.freeze z]
  exact z

theorem ageBound (i : Nat) : age 0 (input w)≤age i (tape p w i) := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    by_cases h : tape p w i=[]
    · rw [h] at ih
      refine Nat.le_trans ih (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2)
        (Nat.le_succ _)) ?_)
      change 5≤2*body _+5;omega
    have e := (Queue.Binary.reaches (c:=(socket p w 0).sender (input w)) rfl
      (prefixLive p w i h)).2.1
    exact Nat.le.intro e

theorem balance (i : Nat) : age 0 (input w)+elapsed p w i=age i (tape p w i) :=
  Nat.add_sub_of_le (ageBound p w i)

theorem meets {i : Nat} (h : Flagged p w i) : (socket p w i).Meets (input w) false := by
  obtain ⟨j,rfl,u,e⟩ := h
  have f := atPin p w e
  have d := balance p w (command j)
  rw [f] at d
  refine ⟨prefixLive _ _ _ ?_,⟨true::true::false::false::false::spell (u++[none]),f,d⟩⟩
  change tape p w (command j)≠[]
  rw [f];exact List.cons_ne_nil _ _

theorem timed (i : Nat) (P : Nat) (g : P%13≠0) :
    aligned (P*elapsed p w i) ↔ Flagged p w i := by
  have z := balance p w i
  have y := boot w
  have a : elapsed p w i%13=0 ↔ age i (tape p w i)%13=0 := by omega
  rw [aligned,product _ _ g,a]
  constructor
  · rintro ⟨t,r⟩
    apply (slotTest p w i).mp
    refine ⟨Nat.pos_of_ne_zero ?_,r⟩
    intro f
    subst i
    have e : elapsed p w 0=0 := Nat.sub_self (age 0 (input w))
    rw [e,Nat.mul_zero] at t;omega
  intro e
  have d := (slotTest p w i).mpr e
  have l := (meets p w e).1
  have f : live (program p) (input w) i := fun j b => l j (Nat.lt_succ_of_lt b)
  have u := Queue.Binary.earlier ((socket p w i).loaded (input w)) rfl f d.1
  exact ⟨Nat.mul_pos (by omega) (Nat.lt_of_le_of_lt (Nat.zero_le _) u),d.2⟩

theorem registration (i : Nat) : aligned (station p w i) ↔ Flagged p w i :=
  timed p w i _ (notZero (socket p w i).power)

theorem heard : Prism.Yes p w ↔ ∃ i, aligned (station p w i) := by
  constructor
  · intro h
    obtain ⟨j,_,e⟩ := Prism.consecutive p w h 0 1
    exact ⟨command j,(registration p w _).mpr ⟨j,rfl,e 0 (by decide)⟩⟩
  rintro ⟨i,h⟩
  obtain ⟨j,_,e⟩ := (registration p w i).mp h
  exact Prism.honest p w e

end Rule30.Copper.Chime
