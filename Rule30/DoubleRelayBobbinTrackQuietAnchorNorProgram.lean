import Rule30.DoubleRelayBobbinTrackQuietAnchorWaveLive

/-! A raw NOR chain on the western branch of an opening.
Each transit takes one Rule 30 tick. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Nor
open Watched.Control
open Watched.Control.Motion
open Watched.Control.Motion.Vault
open Watched.Control.Motion.Vault.Ray (walk wire Report)
open Watched.Control.FeedRail renaming shift → railShift
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def gate (c q : Bool) := !(c || q)
def eval : Word → Bool → Bool
  | [],q => q
  | c::u,q => eval u (gate c q)
def single (c : Bool) : Program := [.push 1 c.toNat,.pulse true]
def stages (u : Word) := u.flatMap single
def payload (u : Word) (x : Nat) := result (stages u) x
def program (u : Word) := stages u ++ Fork.tail

theorem single_ok (x : Nat) (c : Bool) :
    Motion.legal (single c) x=true ∧ (result (single c) x).testBit 0=gate c (x.testBit 0) := by
  have z : (prepend 1 c.toNat x).testBit 0=c :=
    (bottom 1 c.toNat x 0 (by decide)).trans (by cases c <;> decide)
  have v := congrArg (fun m => m.testBit 0) (Motion.trim 1 c.toNat x)
  dsimp only at v
  rw [Nat.testBit_shiftRight] at v
  refine ⟨rfl,?_⟩
  change (Watched.tick true (prepend 1 c.toNat x)).testBit 0=_
  rw [Watched.tick_zero,z,show (prepend 1 c.toNat x).testBit 1=x.testBit 0 from v]
  simp [localRule,gate]

theorem sends (u : Word) (x : Nat) :
    Motion.legal (stages u) x=true ∧ (payload u x).testBit 0=eval u (x.testBit 0) := by
  unfold payload
  induction u generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons c u ih =>
    obtain ⟨_,_,_,a,b⟩ := join (single c) (stages u) (fun _ => false) x
    obtain ⟨f,g⟩ := ih (result (single c) x)
    rw [stages,List.flatMap_cons,←stages,a,b,f,g,(single_ok x c).1,(single_ok x c).2]
    exact ⟨rfl,rfl⟩

theorem span (u : Word) : Motion.width (stages u)=u.length ∧ Motion.time (stages u)=u.length := by
  induction u with
  | nil => exact ⟨rfl,rfl⟩
  | cons c u ih =>
    rw [stages,List.flatMap_cons,←stages,(plus _ _).1,(plus _ _).2,ih.1,ih.2,
      show Motion.width (single c)=1 by rfl,show Motion.time (single c)=1 by rfl,
      List.length_cons]
    omega

theorem size (u : Word) :
    Motion.width (program u)=u.length+229 ∧ Motion.time (program u)=u.length+560 := by
  rw [program,(plus _ _).1,(plus _ _).2,(span u).1,(span u).2,Fork.tail_size.1,Fork.tail_size.2]
  exact ⟨rfl,rfl⟩

def chain (b : Nat) (u : Word) (x : Nat) :=
  railShift (Motion.distance b) (Motion.start (program u) (Fork.back b) x)

theorem flat (b : Nat) (u : Word) (x : Nat) :
    chain b u x=railShift (Motion.width (program u)+Motion.distance b)
      (build (compile (program u) (Fork.back b)) x) := by
  rw [FeedRail.shifts]
  rfl

theorem split (u v : Word) : program (u++v)=stages u ++ program v := by
  simp [program,stages,List.flatMap_append]

theorem moves (b : Nat) (u v : Word) (x : Nat) :
    run (chain b (u++v) x) u.length=chain b v (payload u x) := by
  rw [chain,chain,FeedRail.moved,split]
  exact congrArg (railShift (Motion.distance b)) (by
    have h := Motion.part (sends u x).1 (program v) (Fork.back b)
    rw [(span u).2] at h
    exact h)

theorem signal {t b x : Nat} {u : Word} {z : Row}
    (e : run z t=chain b u x) (f : t+u.length+560≤b) :
    Report z (t+Fork.waitFor b u.length) (eval u (x.testBit 0)) := by
  have s : run z (t+u.length)=Fork.cable b 0 (payload u x) := by
    rw [run_add,e]
    have m := moves b u [] x
    rw [List.append_nil] at m
    exact m
  rw [←(sends u x).2,show t+Fork.waitFor b u.length=t+u.length+Fork.waitFor b 0 by
    unfold Fork.waitFor;omega]
  exact Fork.receive s f

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Nor
