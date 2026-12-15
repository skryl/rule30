import Rule30.DoubleTapeDispatchCadence

/-! The first tag and every later carry use the same stationary
site. A finite approach places the first A register 936 sites east
and preserves the original command. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Ring
open Ruler
open Routing.Op (LeftEq)
open Two.Feedback.Five
set_option Elab.async false

def entry (x : Row) (t : Nat) := FromRay.install x (1-t) t (moveBy 171 material)

variable {x : Row} {t u : Nat} {q p : Bool}

theorem At.periodic (h : At (run x t) false q) : Pulse.eventuallyRepeats x := by
  have a := h.1
  have b := (h.every 2).1
  rw [show Loop.clock 2=false by decide,show date 2=26667 by decide,←run_add] at b
  apply Pulse.half_period (t+26667) t 26667 (center false-(t+26667:Int)) (by decide)
  intro j lo
  have r := b (j+↑(t+26667:Nat)-center false) (by omega)
  have z := a (j+↑(t+26667:Nat)-center false) (by omega)
  rw [view,shift,Int.sub_add_cancel] at r z
  rw [frame,frame,r,show j+↑(26667:Nat)+↑t=j+↑(t+26667:Nat) by omega,z]

theorem entry.high (x : Row) (t u : Nat) (i : Int) (lo : 1-(t:Int)+u≤i) :
    run (entry x t) u i=run x u i := by
  apply light_cone
  intro j _ _
  exact FromRay.high _ _ _ _ j (by omega)

theorem entry.lower (x : Row) (t : Nat) :
    LeftEq (Loop.focus (entry x t) t) (moveBy 171 material) := by
  intro i hi
  rw [Loop.focus,shift,readFrame,entry,FromRay.low _ _ _ _ _ (by omega),
    show i+1-↑t-(1-↑t)=i by omega]

private theorem pair (a : LeftEq x (moveBy 171 material)) : x (-2)=false ∧ x (-1)=false := by
  let op : Routing.Op := ⟨1,2,0,1⟩
  let r := moveBy 170 material
  have p : op.Safe := by constructor <;> decide +kernel
  have e : LeftEq x (op.load r) := a
  have u := (Routing.Op.readied p e).1
  constructor
  · simpa [op] using (u 0 (by decide)).symm
  simpa [op] using (u 1 (by decide)).symm

theorem entry.start (h : Dock (run x t) 1 q p) :
    At (run (entry x t) (t+12117)) false q := by
  have g : Loop.focus (entry x t) t 1=true := by
    rw [Loop.focus,shift,high _ _ _ _ (by omega)]
    exact h.1.head.2
  have b : Loop.focus (entry x t) t 0=q := by
    rw [Loop.focus,shift,Int.zero_add,high _ _ _ _ (by omega),h.command]
  have r := moveBy.send (lower x t) g
  rw [b,resumeAt,Loop.focus,Loop.moved,←run_add,show 171+11946=12117 by decide,
    show (1:Int)+↑(12117:Nat)-↑(2*171+10840:Nat)=center false by decide] at r
  exact r

theorem entry.first (f : First x 0 u q) (h : Dock (run x (u+9)) 1 q p) :
    First (entry x (u+9)) 0 u q := by
  obtain ⟨c,d⟩ := pair (lower x (u+9))
  have b : Loop.focus (entry x (u+9)) (u+9) 0=q := by
    rw [Loop.focus,shift,Int.zero_add,high _ _ _ _ (by omega),h.command]
  have last : run (entry x (u+9)) (u+9) 0=run x (u+9) 0 := by
    rw [Loop.focus,shift,show (-1:Int)+1=0 by decide] at d
    have e := h.1.head.1 15 (by decide)
    rw [show (1:Int)-16+↑(15:Nat)=0 by omega] at e
    exact d.trans (e.trans (by decide)).symm
  have same (k : Nat) (hi : k≤u+9) : run (entry x (u+9)) k 0=run x k 0 := by
    by_cases e : k=u+9
    · exact e.symm ▸ last
    exact high _ _ _ _ (by omega)
  have eq (k : Nat) (lt : k≤u) : tag (entry x (u+9)) 0 k ↔ tag x 0 k := by
    unfold tag
    exact forall_congr' fun i => forall_congr' fun v =>
      iff_of_eq (congrArg (fun bit => bit=(476:Nat).testBit i) (same _ (by omega)))
  refine ⟨(eq u (by omega)).mpr f.1,fun k lt r => f.2.1 k lt ((eq _ (by omega)).mp r),?_⟩
  change run (entry x (u+9)) (u+9+1) 0=q
  rw [run,Rule30.step]
  change localRule (Loop.focus (entry x (u+9)) (u+9) (-2))
    (Loop.focus (entry x (u+9)) (u+9) (-1)) (Loop.focus (entry x (u+9)) (u+9) 0)=q
  rw [c,d,b]
  cases q <;> decide

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Ring
