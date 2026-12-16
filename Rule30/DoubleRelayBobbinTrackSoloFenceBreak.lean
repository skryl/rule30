import Rule30.DoubleRelayBobbinTrackSoloFenceTexture

/-! A prescribed ten-tick stationary signal forces a changed ray at every dyadic offset before the end of the controlled band. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace Fence

theorem breaks {x : Row} {T : Nat} (h : ∀t<T+10,run x t 0=flash t)
    (p : T%31≠0) : ¬∀i≥-(↑T:Int)-9,Ruler.frame x T i=x i := by
  intro e
  apply distinguishes p T
  intro t l
  have a := Ruler.same e t (-↑T-↑t) (by omega)
  rw [←Ruler.add,Ruler.frame,Ruler.frame,show -(↑T:Int)-↑t+↑(T+t:Nat)=0 by omega,
    show -(↑T:Int)-↑t+↑t= -↑T by omega] at a
  rw [←texture h T t (by omega),←a,Nat.add_comm,h _ (by omega)]

theorem dyadic (k : Nat) : 2^k%31≠0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ];omega

theorem lower {x : Row} {A C T : Nat} {g : Int}
    (h : ∀t<T+10,Ruler.frame x (A+(C+t)) (g-↑(C+t:Nat))=flash t)
    (p : T%31≠0) : ¬∀i≥g-↑C-↑T-9,Ruler.frame x T i=x i := by
  intro e
  let y := Origin.place (Ruler.frame x (A+C)) (↑C-g)
  have s : ∀t<T+10,run y t 0=flash t := by
    intro t l
    unfold y
    rw [Origin.evolve,Origin.place]
    have a := h t l
    rw [←Nat.add_assoc,Ruler.add,Ruler.frame] at a
    rwa [show (0:Int)-(↑C-g)=g-↑(C+t:Nat)+↑t by omega]
  apply breaks s p
  intro i v
  have b := Ruler.same e (A+C) (i-(↑C-g)) (by omega)
  rw [←Ruler.add,Nat.add_comm T,Ruler.add,Ruler.frame] at b
  unfold y
  rw [Ruler.frame,Origin.evolve,Origin.place,Origin.place,
    show i+↑T-(↑C-g)=i-(↑C-g)+↑T by omega]
  exact b

end Fence

end Rule30.DoubleRelay.Bobbin.Track.Solo
