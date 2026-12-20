import Rule30.LampStopLoom

/-!
The raw output slots are eight distinct cells on one checkpoint row.
For X0 read from site j+1 in steps of 14 to the west. For X1 start
with site j+14, then take the first seven cells of the X0 pattern.
The padding belongs to the still intact next command packet.
-/
namespace Rule30.LampStop.Loom
open Packet TritLatch TrackSpool DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2500000

def center (m k : Nat) := origin (m-k)
def sample (x : Row) (m k : Nat) := run x (216*k) (center m k+8)

structure Shows (x : Row) (m k : Nat) (s : Fin 3) : Prop where
  reg : Has (run x (216*k)) (center m k) 16 (trit.state s)
  next : k<m → ∃ c, Has (run x (216*k)) (center m k-326) 326 (trit.command c)

structure Trail (x : Row) (m k : Nat) (s : Fin 3) (u : Commands) : Prop where
  room : k+u.length≤m
  read : ∀ a b : Commands,u=a++b → Shows x m (k+a.length) (trit.execute s a)

variable {x : Row} {m k n : Nat} {s : Fin 3} {p : Bool} {u v : Commands}

theorem preparedTrace (f : Loader) (bs : Word) :
    Trail ((encoding f).row bs) (f bs).2.length 0 (f bs).1 (f bs).2 := by
  constructor
  · omega
  intro a b h
  rw [Nat.zero_add]
  have l : a.length≤(f bs).2.length := by rw [h,List.length_append];omega
  constructor
  · have e := prefix_state f bs _ l
    dsimp only at e
    rw [future,h,Machine.stream_append,trit.advance_execute] at e
    rw [h]
    exact e
  intro less
  let m := (f bs).2.length
  have q := ((prepared (f bs).1 (f bs).2).run trit_valid a.length).tape 0
  have e : trit.start (trit.position (origin m) a.length) 0=center m a.length-326 := by
    change origin m+(a.length:Int)*((216:Int)-326)-326*(0+1)=_
    rw [show (216:Int)-326= -110 by decide]
    unfold center origin m
    omega
  rw [e,show trit.ticks=216 by rfl] at q
  have agree := (carries f bs).run (t:=216*a.length) (by omega)
  refine ⟨future (f bs).2 (0+a.length),fun i hi => ?_⟩
  rw [agree _ (by unfold center origin;omega)]
  exact q i hi

theorem loaded (n : Nat) (bs : Word) :
    Trail ((layout n).row bs) (width n bs.length) 0 (stateBit true) (program n bs) := by
  rw [←length n bs]
  exact preparedTrace (prepare n) bs

theorem Trail.split (h : Trail x m k s (u++v)) :
    Trail x m k s u ∧ Trail x m (k+u.length) (trit.execute s u) v := by
  have fit := h.room
  rw [List.length_append] at fit
  refine ⟨⟨by omega,?_⟩,⟨by omega,?_⟩⟩
  · intro a b e
    exact h.read a (b++v) (by rw [e,List.append_assoc])
  intro a b e
  have q := h.read (u++a) b (by rw [e,List.append_assoc])
  rw [List.length_append,←Nat.add_assoc,trit.execute_append] at q
  exact q

theorem Trail.endState (h : Trail x m k s u) :
    Shows x m (k+u.length) (trit.execute s u) :=
  h.read u [] (List.append_nil _).symm

theorem Shows.phaseBit (h : Shows x m k (stateBit p)) : sample x m k=p := by
  have e := h.reg 8 (by decide)
  rw [show (trit.state (stateBit p)).testBit 8=p by cases p <;> decide] at e
  exact e.symm

def stripe (f : Fin 342 → Bool) (b : Bool) : Word :=
  let t := [f 327,f 313,f 299,f 285,f 271,f 257,f 243,f 229]
  Window.trim (if b then f 340 :: t.take 7 else t)

def slot (x : Row) (m k : Nat) (b : Bool) :=
  stripe (fun i => run x (216*k) (center m k-326+↑i.val)) b

private theorem chart : ∀ c s : Fin 3,∀ b : Bool,
    stripe (fun i => (Plan.Packed.join 1 326 (trit.command c) (trit.state s)).testBit i.val) b=
      if s=2 then Weave.letter b else [] := by decide +kernel

theorem Shows.slot (h : Shows x m k s) (l : k<m) (b : Bool) :
    Loom.slot x m k b=if s=2 then Weave.letter b else [] := by
  obtain ⟨c,d⟩ := h.next l
  have u := d.append (b:=trit.state s) (m:=16) (by
    rw [show center m k-326+↑(326:Nat)=center m k by omega]
    exact h.reg)
  rw [Loom.slot,←chart c s b]
  exact congrArg (fun f => stripe f b) (funext fun i => (u i.val i.isLt).symm)

end Rule30.LampStop.Loom
