import Rule30.LampStopShuttleSwitchChain

/-!
At every letter the same moving cursor is cleared twice and rewritten.
A comparison starting with a single changed generated cell reverses
all subsequent cursors and the entire stationary decision. Both the
short and padded layouts have this property.
-/
namespace Rule30.LampStop.Shuttle.Switch
open Packet TritLatch
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2400000

def waits (l n : Nat) : Commands := Sail.idle (Sail.delay l n) ++ [0]

theorem shuttle (bs : Word) : Installed (code.row bs) bs [0] :=
  ⟨start loader bs,fun p => by cases p <;> rfl⟩

theorem sail (bs : Word) (n : Nat) :
    Installed ((Sail.code n).row bs) bs (waits bs.length n) := by
  constructor
  · have h := start (Sail.loader n) bs
    simp only [Sail.loader,Sail.commands,Sail.sectionAt,List.append_assoc] at h
    exact h
  intro p
  rw [waits,Machine.execute_append,Sail.wait]
  cases p <;> rfl

variable {x : Row} {u : Commands} {b c : Bool} {a w : Word}

theorem Installed.step (h : Installed x (a++b::c::w) u) :
    run x (tick (a.length+1)) (site w.length u)=
      following (run x (tick a.length) (site (c::w).length u)) b := by
  have h' : Installed x ((a++[b])++c::w) u := by
    rw [List.append_assoc];exact h
  have eq := h'.fresh.2.2
  rw [List.length_append,show [b].length=1 from rfl,←phase,join,phase] at eq
  rw [eq,h.fresh.2.2]
  rfl

theorem Installed.reversal (h : Installed x (a++b::w) u) :
    (∃ t,pulse.fires (observe x a.length w.length u t)) ↔ ¬pulse.eventually x := by
  constructor
  · rintro ⟨t,g⟩ ⟨s,f⟩
    exact ((h.compared t).mp g).2.2 (((h.train s).mp f).2.2)
  intro q
  refine ⟨due ((a++b::w).length+1) u,(h.compared _).mpr ⟨Nat.le_refl _,by simp,?_⟩⟩
  exact fun halts => q ⟨_,(h.train _).mpr ⟨Nat.le_refl _,by simp,halts⟩⟩

theorem Installed.feedback (h : Installed x (a++b::w) u) :
    let k := a.length
    let j := site w.length u
    let y := observe x k w.length u
    run x (base k+216) j=false ∧ run x (base k+217) j=false ∧
    run x (tick k) j=parity a ∧
    (∀ t<tick k,y t=run x t) ∧ (∀ i,y (tick k) i≠run x (tick k) i ↔ i=j) ∧
    (∀ t,tick k≤t → y t=run (flip (run x (tick k)) j) (t-tick k)) ∧
    (∀ z c v,w=z++c::v →
       let t := tick (k+1+z.length)
       y t (site v.length u)=(!run x t (site v.length u))) ∧
    (∀ t,pulse.fires (run x t) ↔ due ((a++b::w).length+1) u≤t ∧
      (t-due ((a++b::w).length+1) u)%17=0 ∧ Halts CTS.next CTS.halted (source (a++b::w))) ∧
    (∀ t,pulse.fires (y t) ↔ due ((a++b::w).length+1) u≤t ∧
      (t-due ((a++b::w).length+1) u)%17=0 ∧ ¬Halts CTS.next CTS.halted (source (a++b::w))) ∧
    ((∃ t,pulse.fires (y t)) ↔ ¬pulse.eventually x) := by
  refine ⟨h.fresh.1,h.fresh.2.1,h.fresh.2.2,before _ _ _ _,only _ _ _ _,follow _ _ _ _,
    ?_,h.train,h.compared,h.reversal⟩
  rintro z c v rfl
  exact h.links

end Rule30.LampStop.Shuttle.Switch
