import Rule30.LampStopEchoVertical

/-!
A downward break on a single ray. The two cells at its endpoints are high and low respectively. A western lock can therefore suppress every late report.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage

def mark : Nat := 0x1a82a43

private theorem changed (j : Nat) (l : j<25) :
    change afterTest (27-j)=mark.testBit j := by
  have h : Stable afterTest := by
    rw [afterTest,Reset.setup,fixed stable]
    exact prepend _ stable
  have e : ∀i<28,afterTest i=(0xa8f8ba8:Nat).testBit i := by
    intro i g
    have u : ∀q : Fin 28, afterTest q=(0xa8f8ba8:Nat).testBit q.val := by decide +kernel
    exact u ⟨i,g⟩
  have y : ∀q : Fin 25,
      (Repeat.manyBits Echo.first.reverse 0xa8f8ba8).testBit (27-q.val)=mark.testBit q.val :=
    by decide +kernel
  rw [Echo.change,fixed h,fillLocalMany e _ _ (by omega),Repeat.many_ok]
  exact y ⟨j,l⟩

variable {x : Row} {m t : Nat}

theorem stripe (a : At x 36 (14*m)) :
    HiddenTile.Strip (Rule30.run x (Post.fire m)) (-797) 25 mark := by
  have g := (Post.keep (Post.keep (Post.keep (Post.walk a (Nat.le_refl m))))).stage.2
  rw [Nat.sub_self,Nat.mul_zero,Echo.suffix,if_pos rfl] at g
  simp only [←Ruler.add] at g
  rw [show Post.start m+408+408+408+216=Post.fire m by unfold Post.fire;omega] at g
  intro j l
  have v := congrFun g (27-j)
  rw [drop,western,Ruler.frame,show -↑(36+Post.start m+632+632+632+278+(27-j):Nat)+↑(Post.fire m)=
      -797+(j:Int) by unfold Post.fire;omega] at v
  exact v.trans (changed _ l)

theorem pulse (a : At x 36 (14*m)) :
    Rule30.run x (Post.fire m) (-797)=true ∧ Rule30.run x (Post.fire m+12) (-785)=false := by
  have g := stripe a
  have v := HiddenTile.Relay.evolve g 12 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero,Ruler.frame,←Rule30.run_add] at v
  exact ⟨g 0 (by decide),v.trans (by decide +kernel)⟩

theorem prior (a : At x 36 (14*m)) (l : t<Post.start m) :
    Rule30.run x (t+12) (-785)=Rule30.run x t (-797) := by
  have f := Post.drive a l (r:=-797-↑t) (by omega)
  rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,show (-797:Int)-↑t+↑(t+12:Nat)= -785 by omega] at f
  exact f

end Rule30.Grid.Revisit.Majority
