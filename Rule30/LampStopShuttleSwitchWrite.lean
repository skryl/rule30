import Rule30.LampStopShuttleSwitchLog

/-!
A single choice of time and site at an arbitrary internal letter.
Matching the output means agreement of the whole streamed tape,
phase bit and alarm on every tick, including after the last command.
The incoming phase is available in the unedited physical projection.
-/
namespace Rule30.LampStop.Shuttle.Switch
open Packet TritLatch TrackSpool DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2800000

variable {x r : Row} {u : Commands} {p b : Bool} {a w : Word}

theorem Live.rewrite (h : Live x (stateBit p) (queue (a++b::w) u))
    (g : Live r (stateBit p) (queue (a++(!b)::w) u)) (i : Inverts u) :
    let q := visit p a
    let j := cell q b (queue w u).length
    SameLog (patch x (3456*a.length+wait q b) j) (run r) (a++b::w).length u := by
  induction a generalizing p x r with
  | nil =>
    simp only [List.nil_append,visit,List.length_nil,Nat.mul_zero,Nat.zero_add,List.length_cons] at *
    exact h.replaced g i
  | cons d a ih =>
    rw [List.cons_append] at h g
    dsimp only [visit]
    rw [List.cons_append,List.length_cons,List.length_cons,
        show 3456*(a.length+1)+wait (visit (following p d) a) b=
          3456+(3456*a.length+wait (visit (following p d) a) b) by omega]
    apply SameLog.next _ _ _ g.silent
    · rw [patchShift,stepShift]
      exact ih h.normal g.normal
    · have eq : (a++b::w).length=(a++(!b)::w).length := by simp
      have e := g.pair
      rw [←eq] at e
      unfold Switch.pair
      rw [patch,patch,if_pos (by omega),if_pos (by omega)]
      exact h.pair.trans e.symm
    intro t l
    rw [patch,if_pos (by omega)]
    exact h.silent t l

def stamp (a : Word) (b : Bool) := base a.length+wait (parity a) b
def pos (a : Word) (b : Bool) (w : Word) (u : Commands) :=
  cell (parity a) b (queue w u).length
def write (x : Row) (a : Word) (b : Bool) (w : Word) (u : Commands) :=
  patch x (stamp a b) (pos a b w u)

theorem Installed.all (h : Installed x a u) :
    Live x (stateBit true) (queue (true::a) u) := by
  have q := h.1
  rw [peel] at q
  rw [queue,List.flatMap_cons]
  exact q

theorem Installed.mirror (h : Installed x (a++b::w) u)
    (g : Installed r (a++(!b)::w) u) :
    SameLog (write x a b w u) (run r) ((a++b::w).length+1) u := by
  have q := Live.rewrite (a:=true::a) h.all g.all h.2
  dsimp only [visit] at q
  rw [show following true true=true by rfl,phase,List.cons_append,List.length_cons,List.length_cons] at q
  exact q

theorem Installed.generation (h : Installed x (a++b::w) u) :
    let t := stamp a b
    let j := pos a b w u
    run x (t-2) j=false ∧ run x (t-1) j=false ∧ run x t j=(!b) := by
  have e := h.ready
  rw [cons] at e
  have q := e.fresh
  dsimp only at *
  rw [←run_add,←run_add,←run_add] at q
  have u : 2≤wait (parity a) b := by unfold wait;omega
  rw [stamp,show base a.length+wait (parity a) b-2=base a.length+(wait (parity a) b-2) by omega,
    show base a.length+wait (parity a) b-1=base a.length+(wait (parity a) b-1) by omega]
  exact q

def reference (u : Commands) : Loader := fun bs => (stateBit true,script (stream bs)++u)

theorem referenceLoaded (u : Commands) (bs : Word) (i : Inverts u) :
    Installed ((encoding (reference u)).row bs) bs u := ⟨start (reference u) bs,i⟩

theorem referenceTape (u : Commands) (bs : Word) :
    display (run ((encoding (reference u)).row bs)) (16*(bs.length+1)+u.length)
      (bs.length+1)=Code.epoch (source bs) 3 := by
  have h := Loom.preparedTrace (reference u) bs
  simp only [reference,List.length_append,extent,length,
    show 8*(2*(bs.length+1))=16*(bs.length+1) by omega] at h
  rw [original]
  exact finish bs h.split.1

theorem Installed.displayed (h : Installed x a u) :
    display (run x) (16*(a.length+1)+u.length) (a.length+1)=Code.epoch (source a) 3 := by
  have q := h.all.shared (referenceLoaded _ a h.2).all h.2
  rw [List.length_cons] at q
  exact q.equal.trans (referenceTape _ _)

theorem Installed.updated (h : Installed x (a++b::w) u) :
    let l := (a++b::w).length+1
    let y := write x a b w u
    display y (16*l+u.length) l=Code.epoch (source (a++(!b)::w)) 3 ∧
    (∀t,pulse.fires (y t) ↔ due l u≤t ∧ (t-due l u)%17=0 ∧
       Halts CTS.next CTS.halted (source (a++(!b)::w))) := by
  have g := referenceLoaded u (a++(!b)::w) h.2
  have a := h.mirror g
  have d := g.displayed
  have q := g.train
  simp only [List.length_append,List.length_cons] at d q a ⊢
  exact ⟨a.equal.trans d,fun t => (a.alarm t).trans (q t)⟩

end Rule30.LampStop.Shuttle.Switch
