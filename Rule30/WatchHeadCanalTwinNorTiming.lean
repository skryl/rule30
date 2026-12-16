import Rule30.WatchHeadCanalTwinNorDialResult

/-! Connect any list of 209-tick append blocks to any western
continuation, in particular the Trip timing outlet. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Timing
open Rule30.CyclicScan
open Twin (Bits Station after)
open ForwardLoom.Braid (view view_run edit)
open Write (Program Instruction eval consumed appended atBlock heads appendAt)
open FIFO (Fits Trace Event)
open Compass.Pulse (Word)
set_option Elab.async false

def stack (y : Row) : Program → Row
  | [] => y
  | (m,f)::p => Write.control m f (stack y p)

def Loaded (x : Row) (d : Int) (y : Row) (p : Program) (z : Bits) :=
  Station (view x d) (stack y p) z

variable {x y : Row} {d : Int} {p q : Program} {z : Bits} {op : Instruction} {w v : Word}

theorem Loaded.step (h : Loaded x d y (op::p) z) :
    Loaded (run x 209) (d-99) y p (op.2 z) := by
  obtain ⟨m,f⟩ := op
  have a := Write.step (m:=m) (f:=f) (y:=stack y p) h
  have w : after (view x d) 209 (-99)=view (run x 209) (d-99) := by
    funext i
    rw [after,view_run,view,view,view,show d+(-99+i)=d-99+i by omega]
  rw [w] at a
  exact a

theorem Loaded.follow (h : Loaded x d y (p++q) z) :
    Loaded (run x (Write.duration p.length)) (Write.site d p.length) y q (eval p z) := by
  induction p generalizing x d z with
  | nil => simpa [Write.duration,Write.site,run,eval] using h
  | cons a p ih =>
    rw [List.cons_append] at h
    have g := ih h.step
    rw [←run_add] at g
    rw [List.length_cons,show Write.duration (p.length+1)=209+Write.duration p.length by
        unfold Write.duration;omega,
      show Write.site d (p.length+1)=Write.site (d-99) p.length by unfold Write.site;omega]
    exact g

theorem Loaded.visible (h : Loaded x d y p z) : Shown x d z := by
  simpa only [Shown,view,Int.add_zero] using h.2.atCells

theorem Loaded.change (h : Loaded x d y p z) (u : Bits) :
    Loaded (replace x d u) d y p u := by
  have m : view (replace x d u) d=edit (edit (view x d) 10 u.1) 6 u.2 := by
    funext i
    simp [replace,view,edit]
  rw [Loaded,m]
  exact (Twin.Station.high h u.1).low u.2

theorem Loaded.event (a : Loaded x d y (p++op::q) z) (h : Fits (p++op::q) z w v) :
    FIFO.Event x d w p.length := by
  obtain ⟨m,f⟩ := op
  have r : Station (atBlock x d p.length) (Write.control m f (stack y q)) (eval p z) := a.follow
  obtain ⟨b,c,l⟩ := h.split
  rw [FIFO.Fits] at l
  obtain ⟨u,rfl,t⟩ := l
  dsimp only [FIFO.Event]
  rw [Write.read r,Write.append r,c.endState,c.future,FIFO.three]
  refine ⟨?_,Write.exactThree _ _,u,rfl,rfl⟩
  rw [consumed]
  split <;> rfl

theorem Loaded.trace (a : Loaded x d y p z) (h : Fits p z w v) :
    Trace x d w p.length := by
  intro i l
  let b := p.drop i
  have s : b.length>0 := by unfold b;rw [List.length_drop];omega
  have u : p=p.take i++b := (List.take_append_drop _ _).symm
  cases g : b with
  | nil => rw [g] at s;contradiction
  | cons t q =>
    rw [g] at u
    have e : (p.take i).length=i := by rw [List.length_take];omega
    rw [u] at a h
    rw [←e]
    exact a.event h

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Timing
