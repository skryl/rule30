import Rule30.QueueVetoFuseTrackTrial

/-! Any return of the upper rays to a row with a western Flare
exterior forces the earlier upper rays to carry the same medium,
with a finite loss depending only on the return time. -/
namespace Rule30.QueueVeto.FuseTrack
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare (Base same inspect interior)
open Queue.Flare.Mill (slide slideRun)
open Queue.Fast (Clock)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open TrackSignal
open Quick.Seven.Library.Steer.Back (repair restore)
set_option maxRecDepth 8192
set_option Elab.async false
namespace Boundary
open Queue.Flare (bit)


variable {x y : Row} {a p r : Int} {t : Nat}

theorem earlier (h : Base x a p) (l : ∀ i>r,frame y t i=x i) :
    ∀ i>r,i<a-31*↑t →
      y i=bit (p-71*↑t+(i-(a-31*↑t))) := by
  let v : Row := fun i => x (i-↑t)
  have u : ∀ i>r+↑t,v i=run y t i := by
    intro i g
    rw [show v i=x (i-↑t) from rfl,←l (i-↑t) (by omega),frame,Int.sub_add_cancel]
  let z := repair y t (r+↑t) v
  have b : Base (run z t) (a+↑t) p := by
    rw [show run z t=v from (restore u).1]
    intro i e
    rw [show v i=x (i-↑t) from rfl,h _ (by omega),show i-↑t-a=i-(a+↑t) by omega]
  have g := Queue.Flare.Back.past b
  rw [show a+↑t-32*↑t=a-31*↑t by omega] at g
  intro i e f
  have q := (restore u).2 0 (Nat.zero_le _) i (by omega)
  rw [run,run] at q
  exact q.symm.trans (g _ f)

def Blank (y : Row) (r : Int) := ∀ i,r<i → i≤r+6 → y i=false

private theorem block : ∀ k : Fin 143,
    ¬∀ i : Fin 6,bit (↑k.val+↑i.val)=false := by decide +kernel

theorem margin (h : Base x a p) (l : ∀ i>r,frame y t i=x i)
    (g : Blank y r) : a-31*↑t≤r+6 := by
  apply Int.le_of_not_gt
  intro v
  let c := p-71*↑t+(r+1-(a-31*↑t))
  let k : Fin 143 := ⟨(c%143).toNat,by omega⟩
  have q : (↑k.val:Int)=c%143 := by unfold k;dsimp;omega
  apply block k
  intro i
  have b := earlier h l (r+1+↑i.val) (by omega) (by omega)
  rw [g _ (by omega) (by omega)] at b
  apply Eq.trans _ b.symm
  exact Queue.Flare.same (by unfold c at q;omega)

theorem returnAt (c : Clock) (n j : Nat) (g : 2^(j+1)∣c.E+n) :
    ∀ i>c.tap (j+1),frame (c.row n) (c.P*c.E) i=c.x i := by
  obtain ⟨k,e⟩ := g
  rw [←Clock.add,Nat.add_comm n,e]
  intro i l
  have u := c.periodic 0 (j+1) k i l
  rwa [Nat.zero_add,Clock.zero] at u

theorem ceiling (c : Clock) (j : Nat) : c.tap j+↑j<c.d := by
  induction j with
  | zero =>
    rw [Int.natCast_zero,Int.add_zero]
    apply Int.lt_of_not_ge
    intro u
    exact (c.change 0).1 (c.fixed _ _ u)
  | succ j ih => have := c.decrease j;omega

theorem rank (c : Clock) (h : Base c.x a p) (n j : Nat)
    (l : 2^(j+1)∣c.E+n) (g : Blank (c.row n) (c.tap (j+1))) :
    ↑j≤c.d-a+31*↑(c.P*c.E:Nat)+4 := by
  have b := margin h (returnAt c n j l) g
  have z := ceiling c (j+1)
  omega

end Boundary
end Rule30.QueueVeto.FuseTrack
