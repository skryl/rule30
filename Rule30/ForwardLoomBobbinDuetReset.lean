import Rule30.ForwardLoomBobbinDuetRotate

/-! Discard both registers in a prescribed number of sweeps and resume
from a chosen state. Exhaustion at any later cut is equivalent to
eventual emptiness on the entire binary trajectory. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Duet
open Action (act below rep)
open HiddenTile.Ivy.Fifo (Word line)

def flush := startPhase++Scale.erase
def shred (ph v : Tape) : Control :=
  ⟨Scale.code 4 ph [],route ph ph v⟩
def discard (s : State) := shred flush (Exact.key 4 s)

theorem wipes (m : Nat) : act (units m) flush=flush ∧ below (units m) flush=[] := by
  have g : act [1] flush=flush ∧ below [1] flush=[] := by
    rw [flush,Action.extend,Action.below.append,
       show act [1] startPhase=startPhase by rfl,
       show below [1] startPhase=[4] by rfl,Scale.eraseOne.1,Scale.eraseOne.2]
    exact ⟨rfl,rfl⟩
  have h := Scale.copies g m
  have e : rep [] m=[] := by
    clear h
    induction m with
    | zero => rfl
    | succ m ih => rw [rep,ih];rfl
  rw [e] at h
  exact h

theorem shredder {ph : Tape} (v : Tape) (m n : Nat)
    (gm : act (units m) ph=ph ∧ below (units m) ph=[])
    (gn : act (units n) ph=ph ∧ below (units n) ph=[]) :
    turns (lineUp (shred ph v) m n) ph.length=⟨Scale.exit 4 ph,v⟩ := by
  have a : Scale.Short.Maps (Scale.arrival 4 ph) ph (Scale.code 4 ph []) [] :=
    ⟨(Scale.written ..).first,(Scale.written ..).last⟩
  have b : Scale.Short.Maps ph ph (units m) [] := gm
  have e := (a.join b).join (linked (i:=ph) (j:=ph) rfl v)
  have f : Scale.Front 4 (slot (shred ph v) m) ph v := ⟨e.1,e.2⟩
  rw [lineUp,f.run gn.1,gn.2,List.append_nil]

theorem reset (s : State) (m n : Nat) :
    turns (lineUp (discard s) m n) 40=s := by
  rw [discard,show 40=flush.length+1 by rfl,turns.add,shredder _ _ _ (wipes _) (wipes _),
    show Scale.exit 4 flush=4 by rfl]
  exact Exact.unlock _ _

theorem cleared (s : State) (x y : Nat) : Reach (loadPair (discard s) x y) s :=
  Reach.full (reset ..)

theorem rest (w : Word) (t : Nat) :
    (∃j,line source w j=[]) ↔ drains (read w t) := by
  constructor
  · rintro ⟨j,h⟩
    apply Classical.byContradiction
    intro g
    have live (n : Nat) : line source w (Spool.onwards w t n)≠[] := by
      intro l
      apply g
      refine ⟨n,?_⟩
      rw [←Spool.follow,read,l];rfl
    have a : j≤Spool.onwards w t j := by
      clear h
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have k := List.length_pos_iff.mpr (live j)
        rw [Spool.onwards]
        omega
    have z := blank w j (Spool.onwards w t j-j) h
    rw [Nat.add_sub_of_le a] at z
    exact live j z
  rintro ⟨j,h⟩
  rw [←Spool.follow] at h
  refine ⟨Spool.onwards w t j+(line source w (Spool.onwards w t j)).length,?_⟩
  rw [produced,h];rfl

def verdict (b : Bool) : State := if b then ⟨4,[]⟩ else ⟨4,[0]⟩

theorem ends (b : Bool) : drains (verdict b) ↔ b=true := by
  cases b
  · refine iff_of_false ?_ Bool.false_ne_true
    rintro ⟨n,h⟩
    exact Depth.survives [0] ⟨by decide,by simp⟩ n h
  exact iff_of_true ⟨0,rfl⟩ rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Duet
