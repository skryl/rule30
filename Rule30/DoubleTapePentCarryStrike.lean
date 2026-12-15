import Rule30.DoubleTapePentCarryFlow

/-!
A single data intervention at a live zero pair. After one ordinary
return, the altered and unaltered paths share the entire remaining
tape and have opposite signals. All subsequent differences in
commands, arithmetic and the all-tick alarm are determined exactly.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Debit.Flow
open Two.Feedback
open Five.Fourth.Edit (Index)
open Rewrite.Watch (Ready)
set_option Elab.async false

structure Strike (f : Flow) (m : Nat) where
  i : Nat
  gap : Nat
  row : Row
  atZero : f.program i=Edit.op gap
  live : Ready m f.program i row false

namespace Strike

variable {f : Flow} {m : Nat}

def entry (s : Strike f m) := run s.row (Rewrite.Watch.wait m)
def date (s : Strike f m) (r : Index) := Rewrite.Watch.wait m+Edit.date s.gap r
def delay (s : Strike f m) (r : Index) := (Edit.zero s.gap).time-Edit.date s.gap r
def normal (s : Strike f m) (r : Index) := run s.row (s.date r)
def changed (s : Strike f m) (r : Index) := Edit.changed s.entry s.gap r
def distance (s : Strike f m) (r : Index) (n : Nat) := f.opening m (s.i+1) n (s.delay r)
def contact (s : Strike f m) (r : Index) (n : Nat) := f.contact m (s.i+1) n (s.delay r)

theorem one (s : Strike f m) (r : Index) (a : Int) :
    s.changed r a≠s.normal r a ↔ a=Edit.site s.gap r := by
  rw [normal,date,run_add]
  exact Edit.one _ _ _ _

theorem launched (s : Strike f m) :
    Down s.entry ((Edit.op s.gap).make (Rewrite.Watch.tape m f.program (s.i+1))) ∧
      Rewrite.Signal s.entry false := by
  have a := s.live.launch
  rwa [s.atZero] at a

theorem final_write (s : Strike f m) :
    s.normal 3 (-69-↑s.gap)=true ∧ s.changed 3 (-69-↑s.gap)=false := by
  have a : s.normal 3 (-69-↑s.gap)=true := by
    rw [normal,date,run_add,show Edit.date s.gap 3=s.gap+163 by
      unfold Edit.date;change s.gap+157+6=_;omega]
    exact Edit.last s.launched.1 s.launched.2
  have b : (-69:Int)-↑s.gap=Edit.site s.gap 3 := by
    unfold Edit.site Edit.drift
    rw [show Five.Fourth.Edit.pos 3=5 by decide]
    omega
  have v := (s.one 3 _).mpr b
  rw [a] at v
  exact ⟨a,by simpa using v⟩

theorem elapsed (s : Strike f m) (r : Index) :
    s.date r+s.delay r=Rewrite.Watch.period m f.program s.i := by
  have a := Edit.bounds s.gap r
  rw [Rewrite.Watch.period,s.atZero,Edit.op,Chunk.period,date,delay]
  omega

theorem ordinary (s : Strike f m) (r : Index) :
    Ready m f.program (s.i+1) (run (s.normal r) (s.delay r)) false := by
  rw [normal,←run_add,s.elapsed]
  have a := s.live.step f.valid
  rw [s.atZero] at a
  rw [Edit.op,Chunk.active_next] at a
  exact a

theorem altered (s : Strike f m) (r : Index) :
    Ready m f.program (s.i+1) (run (s.changed r) (s.delay r)) true := by
  obtain ⟨a,b⟩ := Edit.reroute s.launched.1 s.launched.2 r
  have v := Rewrite.Watch.open_again a b (Edit.high r).2
  rwa [(Edit.high r).1] at v

theorem commands (s : Strike f m) (r : Index) (n : Nat) :
    let u := f.block (s.i+1+n)
    s.contact r n (s.normal r) u.site≠s.contact r n (s.changed r) u.site ↔
      f.clear (s.i+1) n :=
  Flow.commands (s.ordinary r) (s.altered r) n

theorem data (s : Strike f m) (r : Index) (n : Nat) :
    let u := f.block (s.i+1+n)
    u.source (s.contact r n (s.normal r))=u.source (s.contact r n (s.changed r)) ∧
    (u.result (s.contact r n (s.normal r))≠u.result (s.contact r n (s.changed r)) ↔
      u.bits≠[] ∧ f.clear (s.i+1) n) :=
  Flow.data (s.ordinary r) (s.altered r) n

theorem pulse (s : Strike f m) (h : f.fits m) (r : Index) (t : Nat) :
    different m (run (s.normal r) t) (run (s.changed r) t) ↔
      ∃ n, t=s.distance r n ∧ f.clear (s.i+1) n := by
  have l := h.limit.2 s.i
  rw [s.atZero,Edit.op,Chunk.period] at l
  exact Flow.exact h (s.ordinary r) (s.altered r) (by unfold delay;omega) t

end Strike
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Debit.Flow
