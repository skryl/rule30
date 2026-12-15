import Rule30.DoubleTapeThreeReportEnd

/-!
Shift the terminal period-101 phase before pulling it back across
the complete run. The initial western period is fixed independently
of the program, trit, cut and reporting schedule.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Report.End
open Ruler
set_option Elab.async false

def steps (t : Nat) := (t+304)/5
def cut (t : Nat) : Int := 10*(t:Int)-101*↑(steps t)-44
def west : Period := ⟨List.ofFn (fun i : Fin 101 => stock 0 (-45-i.val)),by rw [List.length_ofFn];decide⟩

variable {x : Row} {q : State} {t : Nat} {j : Int}

theorem stock_bound (d : Down (run x t) Finish.last) (h : Mode (run x t) q)
    (le : j<cut t) : x j=stock 0 (j-10*t) := by
  let n := steps t
  let z := 5*n+4
  let y := shift x (10*t-2)
  have l : 303<z-t := by unfold z n steps;omega
  have a : Finish.Edge y (5*n+4) (27-11*z) 25 := by
    constructor
    · unfold z;omega
    intro r lr
    change frame y z r=_
    rw [frame,show y=(fun i => x (i+ (10*t-2))) by rfl]
    have shift_run (i : Int) :
        run (fun a => x (a+(10*t-2))) z i=run x z (i+(10*t-2)) := by
      simp only [show (fun a => x (a+(10*t-2)))=(fun a => x (a- -(10*t-2))) by
        funext i;rw [Int.sub_neg],Recurrent.translate,Int.sub_neg]
    rw [shift_run,show z=t+(z-t) by omega,run_add]
    rw [Finish.away d h l _ (by omega),stock,stock]
    apply bit.same
    unfold z at *
    omega
  have b := (Finish.rewind (n:=n) a).2
  have s := b (j-(10*t-2)) (by unfold z n;unfold cut at le;omega)
  rw [Ruler.origin,show y=shift x (10*t-2) by rfl,shift,Int.sub_add_cancel,show j-(10*t-2)-2=j-10*t by omega] at s
  exact s

theorem fixed (d : Down (run x t) Finish.last) (h : Mode (run x t) q) (lo : j<cut t) :
    west.read (cut t-j-1).toNat=x j := by
  rw [stock_bound d h lo,Period.read]
  simp only [west,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,stock]
  apply bit.same
  unfold cut at *
  omega

theorem blank (s : Cycle.Stream) (q : State) (k : Nat) (hi : 22≤j) :
    mount s q k j=false := by
  rw [same _ _ _ _ (by omega)]
  exact Cycle.blank _ _ _ hi

@[irreducible] def size (t : Nat) := (22-cut t).toNat

def encoder (s : List Bool → Cycle.Stream) (q : List Bool → State) (k : List Bool → Nat) :
    Encoding where
  left := west
  right := ⟨[false],by decide⟩
  start w := cut (Cycle.time (s w) (k w))
  data w :=
    let t := Cycle.time (s w) (k w)
    List.ofFn fun i : Fin (size t) => mount (s w) (q w) (k w) (cut t+i.val)

theorem physical (s : List Bool → Cycle.Stream) (q : List Bool → State) (k : List Bool → Nat)
    (w : List Bool) : (encoder s q k).row w=mount (s w) (q w) (k w) := by
  funext j
  simp only [Encoding.row,encoder,List.length_ofFn]
  split
  · obtain ⟨d,_,h⟩ := terminal (s w) (q w) (k w)
    exact fixed d h (by assumption)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1;omega
  rw [blank _ _ _ (by unfold size at *;omega)]
  simp [Period.read]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Report.End
