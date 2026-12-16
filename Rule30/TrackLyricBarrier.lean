import Rule30.TrackLyricMidpoint
import Rule30.TrackLyricWait
import Rule30.TrackLyricInterrupt

/-! A sound interruption on the literal pc=0 interpreter must see
past a common prefix that grows with the instance. The first marker
is visible at a regularly spaced set of initial sites. The result
does not transport that marker west. -/
namespace Rule30.TrackLyric.Half
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open TrackDuet (pad)
open Sender (East input)
open Penta.Toll.East.StrikeGrid
open Paired (granted)
open scoped List
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 1800

def site (i : Nat) : Int := 13+16*↑((i+1)*base+2812:Nat)

private theorem literal {u y : Word} {v : Row} {i : Nat} {b : Bool}
    (h : East v u y) (c : u[i]?=some b) : v (13+2*↑i)=b := by
  have a : i<u.length := by
    apply Classical.byContradiction
    intro e
    rw [List.getElem?_eq_none (by omega)] at c
    contradiction
  rw [show (13:Int)+2*↑i=12+↑(2*i+1:Nat) by omega,Sender.payload h _ (by omega),
    pad,if_neg (by omega),if_neg (by omega),show (2*i+1)/2=i by omega,c]
  rfl

variable (p : Two.CM.Table) (x y : Nat)

theorem marker {v : Row} {w : Word} (h : East v (Sender.input p ⟨0,x,y⟩) w)
    (i : Nat) (a : 0<i) (l : i≤2^rank p x y) :
    v (site i)=decide (i=2^rank p x y) := by
  have e := literal h (first p x y i a l)
  rw [site,show (13:Int)+16*↑((i+1)*base+2812:Nat)=13+2*↑(8*((i+1)*base+2812):Nat)
    by omega]
  exact e

theorem extent :
    (Sender.input p ⟨0,x,y⟩).length=16*(stem (2^rank p x y)).length+33554432 := by
  change (Weave.input (tape p x y)).length=_
  rw [Weave.length,size,Sender.magnitude]
  omega

theorem larger {n : Nat} (h : n≤rank p x y) :
    Weave.input (stem (2^n)) <+: Sender.input p ⟨0,x,y⟩ :=
  Sender.mapPrefix (shared p x y _ (Nat.two_pow_pos _) (Nat.pow_le_pow_right (by decide) h))

theorem loop (n : Nat) :
    Weave.input (stem (2^n)) <+: Sender.input Two.CM.example3 ⟨0,0,n⟩ := by
  apply larger
  have := large Two.CM.example3 0 n
  omega

def board (aux : Word → Word) := (Interrupt.install aux).row (Sender.input p ⟨0,x,y⟩)

private theorem same {u v l : Word} {aux : Word → Word}
    (a : u <+: v) (b : u <+: l) (j : Int) (c : j<12+2*(u.length:Int)) :
    (Interrupt.install aux).row v j=(Interrupt.install aux).row l j := by
  by_cases k : j<8
  · have f (t : Word) :
        (Interrupt.install aux).row t=Heartbeat.install.row (Sender.patch t (aux t)) :=
      Release.mountRow _ _ _
    rw [f,f,Heartbeat.built,Heartbeat.built,Controller.row,Controller.row,if_pos k,if_pos k]
  let m := (Interrupt.install aux).row u
  have g : East m u (aux u) := Interrupt.literal _ _
  exact (Sender.agreeEast a g (Interrupt.literal aux _) j (by omega) c).symm.trans
    (Sender.agreeEast b g (Interrupt.literal aux _) j (by omega) c)

theorem common (aux : Word → Word) (j : Int)
    (l : j<12+16*((stem (2^rank p x y)).length:Int)) :
    board p x y aux j=board Two.CM.example3 0 (rank p x y) aux j :=
  same (larger p x y (Nat.le_refl _)) (loop _) j (by rw [Weave.length];omega)

/-- No fixed-length startup inhibition can outlast these common
cones. This obstruction uses only soundness on the example-3 loops. -/
theorem necessary (aux : Word → Word)
    (silent : ∀n t,¬Interrupt.marker (board Two.CM.example3 0 n aux) t)
    (j : Nat) (g : granted (board p x y aux) j) :
    12+16*(stem (2^rank p x y)).length≤524288*j+69281 := by
  apply Nat.le_of_not_lt
  intro s
  let v := board Two.CM.example3 0 (rank p x y) aux
  have a : run (board p x y aux) (524288*j+69108) 168=run v (524288*j+69108) 168 :=
    light_cone (fun z _ _ => common p x y aux z (by omega))
  have b : run (board p x y aux) (524288*j+69116) 165=run v (524288*j+69116) 165 :=
    light_cone (fun z _ _ => common p x y aux z (by omega))
  have f : granted v j := ⟨g.1,a.symm.trans g.2.1,b.symm.trans g.2.2⟩
  obtain ⟨t,h⟩ := (Interrupt.detected aux (Sender.input Two.CM.example3 ⟨0,0,rank p x y⟩)).mpr ⟨j,f⟩
  exact silent _ t h

theorem lowerBound (aux : Word → Word)
    (silent : ∀n t,¬Interrupt.marker (board Two.CM.example3 0 n aux) t)
    (t : Nat) (h : Interrupt.marker (board p x y aux) t) :
    (Sender.input p ⟨0,x,y⟩).length≤t+34077474 := by
  have dates (v : Word) (s : Nat) :
      Interrupt.marker ((Interrupt.install aux).row v) s ↔
        ∃j,granted ((Interrupt.install aux).row v) j ∧ s+524288=524288*j+70515 := by
    rw [Interrupt.install,Release.mountRow]
    exact Interrupt.time (Sender.patch v (aux v)) s
  obtain ⟨j,z,b⟩ := (dates (Sender.input p ⟨0,x,y⟩) t).mp h
  have d := necessary p x y aux silent j z
  rw [extent]
  omega

end Rule30.TrackLyric.Half
