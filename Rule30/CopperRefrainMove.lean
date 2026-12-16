import Rule30.CopperRefrainParse

/-! The old Binary transition plus the increment of slack. There is still exactly one positive outgoing time on every active launch. -/
namespace Rule30.Copper.Refrain
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Queue.Binary (Loaded capacity cost)
open Queue.Fast renaming raw → header

variable (c : Clock)

def delay (j : Nat) := slack c (j+1)-slack c j
def instant (p : CTS.Program) (u : Word) (j : Nat) := Queue.Binary.elapsed p u j+slack c j

/-- Both head matching and the transition cost use the same physical bit. -/
def Step (s : List Nat) (y : Row) (d : Nat) :=
  ∃j w, let b := y (c.tap (j+1))
        accepts c s.sum y j (b::w)=true ∧ d=Queue.Binary.wait c s y j b w+delay c j

variable {p : CTS.Program} {j n : Nat} {b : Bool} {v u : Word}

theorem chosen (g : Loaded c p) (e : c.E+n=age j (b::v))
    (l : (b::v).length≤capacity c (header p).length j) (d : Nat) :
    Step c (shape p) (c.row (n+slack c j)) d ↔ d=cost p j b v+delay c j := by
  have width : (shape p).sum=(header p).length := Queue.Fast.size _
  constructor
  · rintro ⟨i,w,h,f⟩
    rw [width] at h
    obtain ⟨rfl,a⟩ := (parsed c e l _ _).mp h
    obtain ⟨_,rfl⟩ := List.cons.inj a
    rw [Queue.Binary.duration _ g,raw c e] at f
    exact f
  intro h
  refine ⟨j,v,?_⟩
  dsimp only
  rw [width,Queue.Binary.duration _ g,raw c e]
  exact ⟨(parsed c e l _ _).mpr ⟨rfl,rfl⟩,h⟩

theorem still (p : CTS.Program) (e : c.E+n=age j [])
    (d : Nat) : ¬Step c (shape p) (c.row (n+slack c j)) d := by
  rintro ⟨i,w,h,_⟩
  exact List.cons_ne_nil _ _ ((parsed c e (Nat.zero_le _) i _).mp h).2

theorem advance (g : Loaded c p) (e : c.E=age 0 u) (a : live p u (j+1)) :
    ∃d,0<d ∧ (∀t,Step c (shape p) (c.row (instant c p u j)) t ↔ t=d) ∧
      instant c p u j+d=instant c p u (j+1) := by
  obtain ⟨_,f,l⟩ := Queue.Binary.reaches (p:=p) (k:=j) e (fun i h => a i (by omega))
  obtain ⟨_,_,d,v,m,s,_⟩ := Queue.Binary.move g e a
  cases z : (state p u j).tape with
  | nil => exact False.elim (a j (by omega) z)
  | cons b w =>
    rw [z] at f l
    have bnd := (Queue.Binary.rawMove _ g f l d).mp ((m d).mpr rfl)
    have r := monotone c j
    refine ⟨_,Nat.add_pos_left (Queue.Binary.crossed ..).1 _,chosen c g f l,?_⟩
    unfold instant delay
    omega

end Rule30.Copper.Refrain
