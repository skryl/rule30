import Rule30.DoubleRelayBobbinTrackTrace
import Rule30.DoubleRelayBobbinTrackPacked
import Rule30.DoubleRelayBobbinTrackSim
import Rule30.DoubleRelayBobbinTrackCost

/-! Compile a finite synchronized controller once. The duration of a
command can depend on the command being executed. Both its duration
and the data it reads are selected by its own binary tape. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Alphabet
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
variable {α : Type} (a : Alphabet α) (c : Controller α)

def input (w : List α) := a.raw c (mark true w ++ [.last])
def Represents (w : List α) (u : Word) :=
  ∃ v, Packed true w v ∧ u=a.raw c v

theorem represents {w : List α} (hw : w≠[]) : a.Represents c w (a.input c w) :=
  ⟨_,initial hw,rfl⟩

theorem nonempty {w : List α} {u : Word} (r : a.Represents c w u) : u≠[] := by
  obtain ⟨v,p,rfl⟩ := r
  have e : v≠[] := by cases p <;> simp
  obtain ⟨s,t,rfl⟩ := List.exists_cons_of_ne_nil e
  have pos := a.size_pos c
  rw [←List.length_pos_iff,raw,tape_cons,List.length_append,block_length,program_length]
  omega

theorem active {w : List α} {u : Word} (r : a.Represents c w u) : w≠[] := by
  obtain ⟨_,p,_⟩ := r
  exact p.active

theorem simulate (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    {w : List α} {u : Word} (hw : Ready c w) (r : a.Represents c w u) :
    ∃h,u.length%2^(h+2)=2^h ∧
      (if kind c w = .halt then ∃n,Select (a.program c) u h=List.replicate n false
       else a.Represents c (step c w) (Select (a.program c) u h)) := by
  obtain ⟨v,p,rfl⟩ := r
  obtain ⟨t,f,g⟩ := trace c (a.extra c) ne hw p
  obtain ⟨k,m,z⟩ := entry_case a c w
  have d := a.end_offset c f
  rw [m,z] at d
  refine ⟨k,finish_mod d,?_⟩
  have y : Select (a.program c) (a.raw c v) k =
      (a.scan c (entry c w) v).flatMap (emit (a.program c)) := by
    rw [Select,scan,m,z]
  rw [y]
  by_cases h : kind c w=.halt
  · have j : live (entry c w)=false := by rw [entry,h];rfl
    obtain ⟨n,q⟩ := a.scan_stop c f j
    rw [if_pos h,q,zero_emit]
    exact ⟨_,rfl⟩
  rw [if_neg h,a.scan_live c f ((entry_live c w).mpr h),restore]
  exact ⟨_,g h,rfl⟩

theorem correct (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    {w : List α} (hw : w≠[])
    (safe : ∀n,iterateSource (step c) w n≠[] → Ready c (iterateSource (step c) w n)) :
    Weave.Stops (machine (a.program c)).compile (false,a.input c w) ↔
      Halts (step c) (·=[]) w :=
  bridge c (a.program c) (a.Represents c)
    (fun _ _ r => a.nonempty c r) (fun _ _ r => a.active c r)
    (fun _ _ e r => a.simulate c ne e r) safe (a.represents c hw) hw

end Rule30.DoubleRelay.Bobbin.Track.Alphabet
