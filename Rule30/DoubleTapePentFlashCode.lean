import Rule30.DoubleTapePentFlashFinite

/-!
A common exterior for arbitrary five-state streams, with a shorter
inverse cut since the west is quiet immediately after the last
command. No closure commands are needed, even for an empty word.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flash
open Ruler
set_option Elab.async false

def steps (t : Nat) := (t+6)/5
def cut (t : Nat) := 10*(t:Int)-101*↑(steps t)-44
def size (t : Nat) := (44-cut t).toNat

variable {x : Row} {q : State} {t : Nat} {j : Int}

theorem bound (h : End (run x t) q) (le : j<cut t) : x j=stock 0 (j-10*t) := by
  let n := steps t
  let z := 5*n+4
  let y := shift x (10*t-2)
  have l : 6≤z-t := by unfold z n steps;omega
  have a : Three.Finish.Edge y (5*n+4) (27-11*z) 25 := by
    constructor
    · unfold z;omega
    intro r lr
    change frame y z r=_
    rw [frame,show y=(fun i => x (i+(10*t-2))) by rfl]
    have move (i : Int) :
        run (fun a => x (a+(10*t-2))) z i=run x z (i+(10*t-2)) := by
      simp only [show (fun a => x (a+(10*t-2)))=(fun a => x (a- -(10*t-2))) by
        funext i;rw [Int.sub_neg],Recurrent.translate,Int.sub_neg]
    rw [move,show z=t+(z-t) by omega,run_add,h.away _ _ (by omega),stock,stock]
    apply bit.same
    unfold z at *
    omega
  have b := (Three.Finish.rewind (n:=n) a).2
  have s := b (j-(10*t-2)) (by unfold z n;unfold cut at le;omega)
  rw [Ruler.origin,show y=shift x (10*t-2) by rfl,shift,Int.sub_add_cancel,
    show j-(10*t-2)-2=j-10*t by omega] at s
  exact s

theorem fixed (h : End (run x t) q) (le : j<cut t) :
    Three.Report.End.west.read (cut t-j-1).toNat=x j := by
  rw [bound h le,Period.read]
  simp only [Three.Report.End.west,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,stock]
  apply bit.same
  unfold cut at *
  omega

theorem linear (t : Nat) : 51*t/5+129≤size t ∧ size t≤51*t/5+210 := by
  unfold size cut steps
  omega

def encoder (p : List Bool → Stream) (n : List Bool → Nat) (s : List Bool → State) :
    Encoding where
  left := Three.Report.End.west
  right := ⟨[false],by decide⟩
  start w := cut (Stream.clock (p w) (n w))
  data w :=
    let t := Stream.clock (p w) (n w)
    List.ofFn fun i : Fin (size t) => input (p w) (n w) (s w) (cut t+i.val)

theorem physical (p : List Bool → Stream) (n : List Bool → Nat) (s : List Bool → State)
    (w : List Bool) :
    (encoder p n s).row w=input (p w) (n w) (s w) := by
  funext j
  simp only [Encoding.row,encoder,List.length_ofFn]
  split
  · exact fixed (terminal _ _ _) (by assumption)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1;omega
  rw [blank _ _ _ _ (by unfold size at *;omega)]
  simp [Period.read]

theorem specified (p : List Bool → Stream) (n : List Bool → Nat) (s : List Bool → State)
    (w : List Bool) {k : Nat} (h : Regular k (p w)) (hi : k≤40) (q : State) (t : Nat) :
    (alarm k q).fires (run ((encoder p n s).row w) t) ↔
      ∃ i,i<n w ∧ t=date k i ∧ Stream.state (p w) (s w) (i+1)=q := by
  rw [physical]
  exact report h hi _ _ _ _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flash
