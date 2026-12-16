import Rule30.PentaTollEastDuetPin

/-! A different 426-site face for the two existing Duet coordinates.
It collapses all nonqualifying inputs to one of the old messages.
A different incoming phase forces the qualifying message, even when
the current external input is low. Both branches keep the Duet wire. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Paired
open HiddenTile
open HiddenTile.Holly.Home (wait size cover Contact)
open Rule30.Packet (Has agree evolve)
open Plan.Packed (join pack_bit pack_lt)
open Rotor.Front.Pair.Compass (bit)
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8500

def face := 0x9010672cb25b32739b853e6cfc8d188e037113eadac6843954a806ec01b665752d29b99511e01339af0d35475e8511ddfc22a5d4d
def code := join 1 426 face 2
def scan (w : Nat) := evolve (join 1 426 (evolve code 2) w) 8
def symbol (b : Bool) : Duet.Digit := if b then 2 else 3
def value (q a b : Bool) := q || (a && !b)
def input (x : Row) (q : Bool) := symbol (value q (Duet.first x) (Duet.second x))
def phase (q : Bool) : Holly.Value := if q then 1 else 0

structure Ready (x : Row) (q : Bool) : Prop where
  body : Has x 0 426 face
  edge : Contact x (phase q)

theorem before (t : Fin 10) (r : Fin 2) :
    (evolve face t.val).testBit r.val=(Duet.clock t.val).testBit r.val :=
  by decide +revert +kernel

theorem base (v : Fin 8) :
    agree 426 (evolve (join 1 428 code v.val) 2) (evolve code 2)=true :=
  by decide +revert +kernel

theorem gate (w : Fin 64) :
    agree 416 (scan w.val)
      (Duet.jam (symbol (value false (w.val.testBit 0) ((scan w.val).testBit 415))))=true :=
  by decide +revert +kernel

variable {x : Row} {q : Bool}

theorem Ready.initial (h : Ready x false) : Has x 0 428 code := by
  apply h.body.append (m:=2) (b:=2)
  intro k l
  have g := h.edge.2 k l
  rw [show wait (phase false)=0 by rfl,Ruler.origin] at g
  exact g.symm

theorem Ready.wake (h : Ready x false) : Has (Ruler.frame x 2) 0 432
    (join 1 426 (evolve code 2) (Duet.taps x)) := by
  let v : Fin 8 := ⟨group x,pack_lt _ _⟩
  have a := (Has.append h.initial (rawCells x)).after (m:=426) 2 (by decide)
  have b : Has (Ruler.frame x 2) 0 426 (evolve code 2) := by
    intro k l
    rw [Ruler.frame,show 0+↑k+↑(2:Nat)=(0:Int)+↑(2:Nat)+↑k by omega]
    exact a.replace (Nat.le_refl _) (base v) k l
  apply b.append (m:=6)
  intro k l
  simp [Duet.taps,pack_bit,l]

theorem Ready.swept (h : Ready x false) : Has (Ruler.frame x 10) 0 416 (scan (Duet.taps x)) := by
  have a := h.wake.after (m:=416) 8 (by decide)
  intro k l
  rw [show 10=2+8 by rfl,Ruler.add,Ruler.frame,
    show 0+↑k+↑(8:Nat)=(0:Int)+↑(8:Nat)+↑k by omega]
  exact a k l

/-- The old grant switches to phase 1, whose boundary is fixed
through nine ticks. Its four-cell cover supplies the tenth pair. -/
def rim (t : Nat) : Nat := [3,0,2,1,3,0,2,1,3,0][t]!
def fixed : Nat → Nat
  | 0 => face
  | t+1 => evolve (join 1 426 (fixed t) (rim t)) 1

theorem rimBefore (k : Fin 9) (j : Fin 2) :
    (rim k.val).testBit j.val=bit (93+11*↑k.val+((426+↑j.val)-426)) :=
  by decide +revert +kernel

theorem rimLast (j : Fin 2) : (rim 9).testBit j.val=(cover 1).testBit j.val :=
  by decide +revert +kernel

theorem stock (h : Contact x 1) (t : Nat) (a : t<10) :
    Has (Ruler.frame x t) 426 2 (rim t) := by
  intro i l
  by_cases d : t=9
  · subst t
    have v := h.2 i (by change i<4;omega)
    rw [show wait 1=9 by decide] at v
    rw [v]
    exact rimLast ⟨i,l⟩
  rw [h.1 t (by change t<9;omega) (426+↑i) (by omega) (by omega)]
  exact rimBefore ⟨t,by omega⟩ ⟨i,l⟩

theorem Ready.alternate (h : Ready x true) (t : Nat) (l : t≤10) :
    Has (Ruler.frame x t) 0 426 (fixed t) := by
  induction t with
  | zero => rw [Ruler.origin];exact h.body
  | succ t ih =>
    have a := ((ih (by omega)).append (m:=2) (stock h.edge t (by omega))).after
      (m:=426) 1 (by decide)
    intro k u
    rw [Ruler.add,Ruler.frame,show 0+↑k+↑(1:Nat)=(0:Int)+↑(1:Nat)+↑k by omega]
    exact a k u

theorem Ready.started (h : Ready x q) :
    Has (Ruler.frame x 10) 0 416 (Duet.jam (input x q)) := by
  cases q
  · have a : (Duet.taps x).testBit 0=Duet.first x := by rw [Duet.taps,pack_bit];rfl
    have b : (scan (Duet.taps x)).testBit 415=Duet.second x := h.swept 415 (by decide)
    rw [input,←a,←b]
    exact h.swept.replace (Nat.le_refl _) (gate ⟨Duet.taps x,pack_lt _ _⟩)
  have a : agree 416 (fixed 10) (Duet.jam 2)=true := by decide +kernel
  rw [show input x true=2 by simp [input,value,symbol]]
  exact (h.alternate 10 (by decide)).replace (by decide) a

/-- With site 169 low, the first raw high always qualifies, whatever
the other four bits of the exposed six-site prefix. -/
theorem isolated (w : Fin 64) :
    w.val.testBit 1=false → (scan w.val).testBit 415=(!w.val.testBit 0) :=
  by decide +revert +kernel

theorem Ready.neighbor (h : Ready x false) (l : Ruler.frame x 2 427=false) :
    Duet.second x=(!Duet.first x) := by
  have a := isolated ⟨Duet.taps x,pack_lt _ _⟩
  have b : (scan (Duet.taps x)).testBit 415=Duet.second x := h.swept 415 (by decide)
  dsimp only at a
  rw [b,Duet.taps,pack_bit,pack_bit] at a
  exact a l

theorem Ready.late (h : Ready x q) :
    Duet.second x=(!value q (Duet.first x) (Duet.second x)) := by
  have a : ∀v,(Duet.jam (symbol v)).testBit 415=(!v) := by decide +kernel
  exact (h.started 415 (by decide)).symm.trans (a _)

end Rule30.Penta.Toll.East.StrikeGrid.Paired
