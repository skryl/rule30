import Rule30.ForwardLoomEscortShield

/-! A one-tick test. The prescribed lower field spells the first
64 detector cells once, then reaches a protected wall. -/
namespace Rule30.ForwardLoom.Balance
open HiddenTile
open Scale (mark evolve detector)
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue.Flare

def west : Row := fun i => Escort.target (i+40)
def finalRow : Row := fun i =>
  if i< -64 then Restart.under evolve (-40) 24 west i
  else mark.testBit (i+64).toNat

def Finish (x : Row) := ∀ i<0,x i=finalRow i

private theorem clash : ∀ t : Fin 24, 0<t.val → ¬∀ i : Fin 12,
    (evolve t.val).testBit i.val=mark.testBit (t.val+i.val) := by
  decide +kernel

private theorem avoid : ∀ t : Fin 11, ¬∀ i : Fin 15,
    mark.testBit i.val=bit (18+39*↑t.val+(-15+↑i.val)) := by
  decide +kernel

variable {x : Row}

theorem Finish.strip (h : Finish x) : Strip x (-64) 64 mark := by
  intro i hi
  rw [h _ (by omega),finalRow,if_neg (by omega),show ((-64:Int)+↑i+64).toNat=i by omega]

theorem Finish.contact (h : Finish x) : detector.fires x ↔ x 0=false := by
  have g := Scale.fires x 0
  rw [run,Ruler.origin,Int.natCast_zero,Int.sub_zero] at g
  rw [g]
  constructor
  · intro a
    simpa using (a 64 (by decide)).trans Scale.top.2
  intro b i hi
  by_cases e : i=64
  · rw [e,show (-64:Int)+↑(64:Nat)=0 by decide,b,Scale.top.2]
  exact h.strip _ (by omega)

theorem Finish.evolved (h : Finish x) (t : Nat) :
    Strip (frame x t) (-64) (64-2*t) (evolve t) := by
  induction t with
  | zero => rw [Ruler.origin];exact h.strip
  | succ t ih =>
    rw [show 64-2*(t+1)=64-2*t-2 by omega]
    exact ih.next

theorem Finish.earlier {t T : Nat} (h : Finish (run x T)) (l : t<T) (g : T≤t+23) :
    ¬detector.fires (run x t) := by
  intro f
  let d := T-t
  apply clash ⟨d,by unfold d;omega⟩ (by change 0<d;unfold d;omega)
  intro i
  have p := Scale.reached f d i.val (by unfold d;omega)
  rw [frame,show (-64:Int)-↑t+↑i.val+↑(t+d)= -64+↑(d+i.val:Nat) by omega,
    show t+d=T by unfold d;omega,h.strip _ (by unfold d;omega)] at p
  exact p.symm

theorem Finish.wall (h : Finish x) : ∀ i< -40,run x 24 i=west i := by
  have z : ∀ i< -40,run x (0+24) i=west i := by
    apply Restart.realized (c:=evolve)
    · intro i hi
      rw [run,h _ (by omega),finalRow,if_pos (by omega)]
    intro t ht
    rw [Nat.zero_add,show (-40:Int)-↑(24:Nat)-↑(0:Nat)= -64 by decide]
    intro i hi
    exact h.evolved t i (by omega)
  exact z

private def move (y : Row) : Row := fun i => y (i-40)

private theorem moved (y : Row) (t : Nat) (i : Int) :
    run (move y) t i=run y t (i-40) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem Finish.later (h : Finish x) {t : Nat} (g : 0<t) : ¬detector.fires (run x t) := by
  intro a
  have f := (Scale.fires x t).mp a
  by_cases u : t<24
  · apply clash ⟨t,u⟩ g
    intro i
    have z := h.evolved t i.val (by omega)
    have b := f (t+i.val) (by omega)
    rw [show (-64:Int)-↑t+↑(t+i.val:Nat)= -64+↑i.val by omega] at b
    exact z.symm.trans b
  have w : Escort.Closed (move (run x 24)) := by
    intro i hi
    rw [move,h.wall _ (by omega),west,Int.sub_add_cancel]
  let d := t-24
  apply avoid ⟨d%11,by omega⟩
  intro i
  have z := w.hold d (-24+↑i.val) (by omega)
  rw [moved,←run_add,show 24+d=t by unfold d;omega,
    show (-24:Int)+↑i.val-40= -64+↑i.val by omega,
    show (-24:Int)+↑i.val-(-9)= -15+↑i.val by omega] at z
  have b := f i.val (by omega)
  rw [frame,show (-64:Int)-↑t+↑i.val+↑t= -64+↑i.val by omega] at b
  exact b.symm.trans z

end Rule30.ForwardLoom.Balance
