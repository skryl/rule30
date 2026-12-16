import Rule30.CopperScaleTie

/-! One fixed encoding indexed solely by raw tape length. Use the smaller reference age, breaking ties in favor of the Y observation. At zero gap, every bisection step has zero width. -/
namespace Rule30.Copper.Scale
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

def first (a b : Nat) := decide (Verse.number a b true≤Verse.number a b false)
def gap (a b : Nat) := Verse.number a b (!first a b)-Verse.number a b (first a b)
def date (a b : Nat) :=
  Verse.appointment (Verse.host a b 0) (Verse.tape a b (first a b)) (first a b)
    (gap a b) (Verse.reserve a b)
def socket (a b : Nat) := Verse.host a b (date a b)
def geometry (r : Nat) : Socket := socket (parameters r).1 (parameters r).2
def build (f : Nat → Socket) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start u := (Chant.encoding (f u.length)).start u
  data u := (Chant.encoding (f u.length)).data u

theorem assembled (f : Nat → Socket) (u : Word) :
    (build f).row u=Chant.board (f u.length) u := Chant.installed (f u.length) u

def code := build geometry

theorem installed (u : Word) : code.row u=Chant.board (geometry u.length) u :=
  assembled geometry u

theorem order {a b : Nat} (h : a<b) : first a b=Verse.early a b := by
  have d : Verse.number a b true≠Verse.number a b false := by
    have l := Verse.order h
    cases e : Verse.early a b <;> rw [e] at l
    · exact Nat.ne_of_gt l
    exact Nat.ne_of_lt l
  exact decide_eq_decide.mpr (show Verse.number a b true≤Verse.number a b false ↔
      Verse.number a b true<Verse.number a b false by omega)

theorem strict {a b : Nat} (h : a<b) : date a b=Verse.delay a b := by
  rw [date,gap,order h];rfl

theorem noGap (f : Nat → Bool) (n t : Nat) : Unison.bisect f 0 n t=t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Unison.bisect,Nat.zero_mul,Nat.add_zero]
    split <;> exact ih

theorem settled (q : Socket) (u : Word) (t : Nat) :
    let j := Verse.settle q u true t
    t≤j ∧ Unison.measure q u j=true := by
  have p (z : Nat) : Verse.polarity q u true z= !Unison.measure q u z := Bool.xor_true _
  unfold Verse.settle
  split
  · rename_i e
    have w := Verse.reversal q u true t 0
    rw [Nat.mul_one,e,p] at w
    exact ⟨Nat.le_add_right _ _,Bool.not_inj w⟩
  rename_i e
  rw [p] at e
  exact ⟨Nat.le_refl _,(show ∀v : Bool,¬(!v)=true → v=true by decide) _ e⟩

theorem square (a : Nat) : date a a=Verse.settle (Verse.host a a 0) (Verse.tape a a true)
    true (Verse.reserve a a) := by
  have w : first a a=true := decide_eq_true (Nat.le_refl (Verse.number a a true))
  have d : gap a a=0 := by
    rw [gap,w]
    exact Nat.sub_self (Verse.number a a true)
  rw [date,d,w,Verse.appointment,noGap]

def Valid (a b : Nat) (v : Bool) := a<b ∨ (a=b ∧ v=true)

theorem calibration {a b : Nat} {v : Bool} (h : Valid a b v) :
    Verse.reserve a b≤date a b ∧
    Unison.measure (socket a b) (Verse.tape a b v) (date a b)=v := by
  rcases h with h|⟨rfl,rfl⟩
  · rw [socket,strict h]
    exact Verse.setting h v
  rw [socket,Verse.sameClock,square]
  exact settled (Verse.host a a 0) (Verse.tape a a true) (Verse.reserve a a)

end Rule30.Copper.Scale
