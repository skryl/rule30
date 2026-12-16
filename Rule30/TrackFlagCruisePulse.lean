import Rule30.TrackFlagCruiseLens

/-! Three successive displacements encode a letter. The reader
receives only views, retaining two prior displacement estimates. -/
namespace Rule30.TrackFlag.Glide.Cruise
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Raw (drop)
set_option Elab.async false
set_option maxHeartbeats 2200000

def letter (a b : Int) : Int := if a=2 then 1 else if b=2 then -1 else -2

def decode (high : Bool) (a b c : Option Int) : Option Int :=
  if high ∧ c=some 1 then
    match a,b with
    | some v,some u => some (letter v u)
    | _,_ => none
  else none

def message (p : CTS.Program) (x : Row) (t : Nat) :=
  decode (view p x t 0) (observed p x (t-2)) (observed p x (t-1)) (observed p x t)

variable {p : CTS.Program} {t e d : Nat} {x : Row} {w : Word} {v : Int}

theorem arrival (h : message p x t=some v) :
    run x t (path p t)=true ∧ observed p x t=some 1 := by
  unfold message decode at h
  split at h
  · rename_i z
    simpa only [view,Int.add_zero] using z
  contradiction

theorem event (h : message p ((Queue.code p).row w) t=some v) :
    ∃e d,Event p e t d := by
  obtain ⟨g,u⟩ := arrival h
  cases t with
  | zero => rw [startBlank] at g;contradiction
  | succ t =>
    apply Classical.byContradiction
    intro n
    have k := sound (by omega) u
    have q := ordinary n
    have z : lag p (t+1)=0 := by omega
    rw [blank w z] at g
    contradiction

theorem labeled (h : Event p e t d) :
    letter (velocity p (t-2)) (velocity p (t-1))=1-↑(drop p t) := by
  obtain ⟨_,a,b⟩ := arrived h
  rw [letter,a,b]
  cases h with
  | reset z => rw [Raw.reset];decide
  | photo z i r l => rw [Raw.photo];cases r <;> decide

theorem signed (h : message p ((Queue.code p).row w) t=some v) :
    v=1-↑(drop p t) := by
  obtain ⟨e,d,y⟩ := event h
  have g := age y
  rw [←labeled y]
  unfold message decode at h
  split at h
  · cases a : observed p ((Queue.code p).row w) (t-2) <;>
      cases b : observed p ((Queue.code p).row w) (t-1) <;> simp only [a,b,reduceCtorEq] at h
    rw [sound (by omega) a,sound (by omega) b]
    exact (Option.some.inj h).symm
  contradiction

theorem emits (h : Event p e t d) (g : run x t (path p t)=true)
    (w : visible p x t 0 6) : (message p x t).isSome=true := by
  have l := age h
  have f := past (by omega) w
  have k := past (by omega) f
  rw [Nat.sub_sub,show 1+1=2 from rfl] at k
  unfold message decode
  rw [identified (by omega) w (by decide) (by decide),
    identified (by omega) f (by decide) (by decide),identified (by omega) k (by decide) (by decide),
    (arrived h).1,if_pos ⟨by rw [view,Int.add_zero,g],rfl⟩]
  rfl

end Rule30.TrackFlag.Glide.Cruise
