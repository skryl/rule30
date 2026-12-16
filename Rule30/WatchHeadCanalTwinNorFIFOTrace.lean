import Rule30.WatchHeadCanalTwinNorFIFO

/-! Every earlier block shows the three actual source heads at
fixed spacetime offsets and the entire source append in one row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.FIFO
open Rule30.CyclicScan.Twin (Bits)
open Meter.Thirteen.Cycle (program)
open Flare.Focus.Path (state)
open Compass.Pulse (Word)
open Write (Program Instruction consumed appended eval Triple atBlock heads appendAt Loaded)
set_option Elab.async false

def Event (x : Row) (d : Int) (w : Word) (i : Nat) :=
  let r := atBlock x d i
  (heads r).length=3 ∧ Triple (heads r) (appendAt r) ∧
  ∃u,state program w (3*i)=CTS.initial program (heads r++u) ∧
     state program w (3*i+3)=CTS.initial program (u++appendAt r)

def Trace (x : Row) (d : Int) (w : Word) (k : Nat) :=
  ∀i<k,Event x d w i

variable {x : Row} {d : Int} {p q : Program} {op : Instruction} {z : Bits} {w v : Word}

theorem Fits.split (h : Fits (p++q) z w v) :
    ∃u,Fits p z w u ∧ Fits q (eval p z) u v := by
  induction p generalizing z w with
  | nil => exact ⟨w,rfl,h⟩
  | cons op p ih =>
    rw [List.cons_append,Fits] at h
    obtain ⟨r,l,g⟩ := h
    obtain ⟨u,b,c⟩ := ih g
    exact ⟨u,by rw [Fits];exact ⟨r,l,b⟩,c⟩

theorem Fits.event (h : Fits (p++op::q) z w v) (a : Loaded x d (p++op::q) z) :
    Event x d w p.length := by
  obtain ⟨g,t⟩ := a.report
  obtain ⟨b,c,l⟩ := h.split
  rw [Fits] at l
  obtain ⟨u,rfl,f⟩ := l
  dsimp only [Event]
  rw [g,t,c.endState,c.future,three]
  refine ⟨?_,Write.exactThree _ _,u,rfl,rfl⟩
  rw [consumed]
  split <;> rfl

theorem Fits.trace (h : Fits p z w v) (a : Loaded x d p z) :
    Trace x d w p.length := by
  intro i l
  obtain ⟨left,y,right,e,r⟩ : ∃left : Program,∃y right,p=left++y::right ∧ left.length=i := by
    let b := p.drop i
    have s : b.length>0 := by unfold b;rw [List.length_drop];omega
    have v : p=p.take i++b := (List.take_append_drop _ _).symm
    cases g : b with
    | nil => rw [g] at s;contradiction
    | cons y q =>
      rw [g] at v
      exact ⟨_,y,q,v,by rw [List.length_take];omega⟩
  subst p
  rw [←r]
  exact h.event a

theorem Event.heads {i : Nat} (a : Event x d w i) :
    [(state program w (3*i) ).tape.head?,(state program w (3*i+1)).tape.head?,
      (state program w (3*i+2)).tape.head?]=(Write.heads (atBlock x d i)).map some := by
  obtain ⟨_,t,u,l,_⟩ := a
  have e (j : Nat) :
      state program w (3*i+j)=state program (Write.heads (atBlock x d i)++u) j := by
    rw [state,Flare.Focus.Path.plus]
    change iterateSource CTS.next (state program w (3*i)) j=_
    rw [l];rfl
  rw [l,e 1,e 2]
  exact (t u).1

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.FIFO
