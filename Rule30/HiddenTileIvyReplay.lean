import Rule30.HiddenTileIvyTail

/-! A replay after a one-cell veto has a precise cyclic-tag
meaning at every future turn. The next waiting symbol moves to
the head. Every later appendant uses its original phase. -/
namespace Rule30.HiddenTile.Ivy.Fifo
open Twig (input state Strike)
open CTS (Program Config)

def revised (p : Program) (w : Word) (k u : Nat) :=
  rest p (k+1) (line p w k).tail u

variable {x : Row} {p : Program} {w : Word} {k d j : Nat}

theorem revised.source (p : Program) (w : Word) (k u : Nat) :
    revised p w k u=
      (iterateSource CTS.next (⟨cursor p (k+1),(line p w k).tail⟩ : Config p) u).tape :=
  rest.source ..

theorem revised.code (s : Guarded p) (h : Fits p w) (k u : Nat) :
    updated (feed p) 0 (input w) k (k+1+u)=input (revised p w k u) := by
  rw [updated.after,discarded,stateAt h,h k,Nat.zero_add]
  exact rest.state s (h k).tail (h k).short _ _

theorem revised.fits (s : Guarded p) (h : Fits p w) (k u : Nat) : Fifo.fits (revised p w k u) :=
  rest.fitsAll s (h k).tail (h k).short _

theorem Loaded.editStored (g : Loaded x p w) (a : occupied x k) (v : Strike d j) (u : Nat) :
    packet (veto x k d j) (k+1+u)=updated (feed p) 0 (input w) k (k+1+u) := by
  have e := (Aligned.restart g (k:=k) a v).stored u
  have z : machine (veto x k d j (period*(k+1+u)))=
      run (restart (machine x) k d j) (194945*u) := by
    rw [←show edit (machine x) k d j (period*(k+1+u))=
      machine (veto x k d j (period*(k+1+u))) by
        rw [machine,veto,machine,Willow.view_change,
          show (943:Int)+↑j-16856= -15913+↑j by omega];rfl,
      Nat.mul_add,edit.after _ _ _ _ _ v]
    rfl
  rw [←z,machine,Fir.view,Fir.view] at e
  rw [packet,show veto x k d j (period*(k+1+u)) 16860=_ from e.1,
    show veto x k d j (period*(k+1+u)) 16863=_ from e.2,Twig.pair.restore,updated.after]

theorem Loaded.replay (g : Loaded x p w) (s : Guarded p) (h : fits w)
    (a : occupied x k) (v : Strike d j) (u : Nat) :
    read (veto x k d j) (k+1+u)=revised p w k u := by
  rw [read,g.editStored a v,revised.code s (s.all h)]
  exact revised.fits s (s.all h) _ _

theorem Loaded.replayEmpty (g : Loaded x p w) (s : Guarded p) (h : fits w)
    (a : occupied x k) (v : Strike d j) (u : Nat) :
    emptyAt (veto x k d j) 0 (anchor (k+1+u)+65) ↔ revised p w k u=[] := by
  rw [Ready.editedEmpty g a v]
  constructor
  · rintro ⟨q,t,e⟩
    rw [show q=k+1+u by unfold anchor period at t;omega,revised.code s (s.all h)] at e
    exact (revised.fits s (s.all h) _ _).empty.mp e
  intro l
  exact ⟨_,rfl,by rw [revised.code s (s.all h),l];rfl⟩

end Rule30.HiddenTile.Ivy.Fifo
