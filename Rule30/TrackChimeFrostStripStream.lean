import Rule30.TrackChimeFrostStripProgram

/-! An active post every sixteen eastgoing rays. The first post
starts from a constant high. Inactive rays just pass the pair west. -/
namespace Rule30.TrackChime.Frost.Strip
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

abbrev Holder := Option (Bool × Post)

def feed (r : Holder) (v : Grid.Pair) : Holder × Grid.Pair :=
  match r with
  | none => (none,v)
  | some (start,d) =>
    let b := act d (if start then (true,true) else v)
    (some (start,b.1),b.2)

variable (p : CTS.Program) (w : Word)

def program (j : Nat) := ((ops p w)[j]?).getD idle
def streams (u : Nat) := ((ops p w).take ((u+15)/16)).foldl shift (initial p w)
def signal (u n : Nat) := atTick (streams p w u) n
def stored (u n : Nat) : Holder :=
  if u%16=0 then some (decide (u=0),memory (streams p w u) (program p w (u/16)) n)
  else none

theorem plus (u : Nat) (h : u%16=0) :
    streams p w (u+1)=shift (streams p w u) (program p w (u/16)) := by
  rw [streams,streams,show (u+1+15)/16=u/16+1 by omega,show (u+15)/16=u/16 by omega,
    List.take_succ,List.foldl_append,program]
  cases (ops p w)[u/16]? with
  | none => exact (skip _).symm
  | some _ => rfl

theorem hold (u : Nat) (h : u%16≠0) :
    streams p w (u+1)=streams p w u := by
  rw [streams,streams,show (u+1+15)/16=(u+15)/16 by omega]

theorem high (n : Nat) (h : span p w≤n) : signal p w 0 n=(true,true) := by
  change (decide (span p w≤n),decide (span p w≤n))=_
  rw [decide_eq_true h]

theorem advance (u n : Nat) (v : Grid.Pair) (l : span p w≤n+u)
    (e : u≠0 → v=signal p w u n) :
    feed (stored p w u n) v=(stored p w u (n+1),signal p w (u+1) n) := by
  by_cases g : u%16=0
  · have a : (if decide (u=0) then (true,true) else v)=signal p w u n := by
      by_cases s : u=0
      · subst u
        exact (high p w n l).symm
      simp [s,e s]
    simp only [stored,if_pos g,feed,a,signal,tick,plus _ _ _ g]
  simp only [stored,if_neg g,feed,signal,hold _ _ _ g]
  exact congrArg (fun z => (none,z)) (e (by omega))

theorem early (u n : Nat) (l : n<span p w) : signal p w u n=(false,false) := by
  have z (xs : List Op) (s : Streams) (g : atTick s n=(false,false)) :
      atTick (xs.foldl shift s) n=(false,false) := by
    induction xs generalizing s with
    | nil => exact g
    | cons a xs ih =>
      rw [List.foldl_cons]
      apply ih
      simp only [atTick,Prod.mk.injEq] at g
      simp only [atTick,shift,pick,Divider.choose,g,Bool.false_and]
      split <;> simp [Divider.choose,g]
  apply z
  simp [atTick,initial,source,show ¬span p w≤n by omega]

def ready (d : Op) : Post := (d,⟨0,Nat.two_pow_pos _⟩,⟨0,Nat.two_pow_pos _⟩)

theorem clean (u n : Nat) (l : n≤span p w) (d : Op) :
    memory (streams p w u) d n=ready d := by
  have a (j : Nat) (h : j<n) : (streams p w u).1 j≠true ∧ (streams p w u).2 j≠true := by
    have g := early p w u j (by omega)
    simp only [signal,atTick,Prod.mk.injEq] at g
    simp [g]
  have x := Divider.silent (streams p w u).1 0 n (Nat.zero_le _) (fun j _ h => (a j h).1)
  have y := Divider.silent (streams p w u).2 0 n (Nat.zero_le _) (fun j _ h => (a j h).2)
  simp only [memory,Divider.slot,x,y,Divider.tally,Nat.zero_mod]
  rfl

theorem output (n : Nat) (h : 0<n) :
    signal p w (span p w) n=Grid.input p (tape p w) (origin p (tape p w)) n := by
  have e : (ops p w).length≤(span p w+15)/16 := by
    have g := fits p w
    unfold span
    omega
  rw [signal,streams,List.take_of_length_le e,opened _ _ _ h]

end Rule30.TrackChime.Frost.Strip
