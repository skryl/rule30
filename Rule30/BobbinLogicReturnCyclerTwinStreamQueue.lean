import Rule30.BobbinLogicReturnCyclerTwinStreamRun

/-! The same bank works with any input words satisfying a one-bit
read relation. The alternative installation in StreamDelay uses
polynomial space. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
set_option Elab.async false

def Ready (e : Tape) : Word → Tape → Prop
  | [],c => c=e
  | b::w,c => ∃t, Sends (phases b) c ((phases b).tail++[0]) t ∧ Ready e w t

theorem original (e : Tape) (w : Word) : Ready e w (stack e w) := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ⟨_,pop e b w,ih⟩

theorem Ready.prefix {e c : Tape} {w z : Word} (h : Ready e (w++z) c) (v : Word) :
    ∃t, Ready e z t ∧ turns ⟨0,bank v++c⟩ (5*w.length)=⟨0,bank (run v w)++t⟩ := by
  induction w generalizing c v with
  | nil => exact ⟨c,h,rfl⟩
  | cons b w ih =>
    obtain ⟨u,j,g⟩ := h
    obtain ⟨t,i,d⟩ := ih g (v.flatMap (change b))
    refine ⟨t,i,?_⟩
    rw [List.length_cons,show 5*(w.length+1)=5+5*w.length by omega,
      turns.add,actOne j,d,run]

theorem Ready.finish {e c : Tape} {w : Word} (h : Ready e w c) (v : Word) :
    turns ⟨0,bank v++c⟩ (5*w.length)=⟨0,bank (run v w)++e⟩ := by
  have j : Ready e (w++[]) c := by rw [List.append_nil];exact h
  obtain ⟨t,q,d⟩ := j.prefix v
  rw [Ready] at q
  rw [d,q]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream
