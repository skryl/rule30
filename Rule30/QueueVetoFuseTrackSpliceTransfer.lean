import Rule30.QueueVetoFuseTrackSpliceBound

/-! Correct the rightmost toggled ray hypothetically. All higher
rays are untouched. The correction commutes with any moving-frame
evolution on this upper half because Rule 30 is left permutive. -/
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
namespace Splice
open Queue.Flare (bit)


variable {x y : Row} {r a p : Int} {t δ : Nat}

def edit (y : Row) (r : Int) := Phase.modify y r true

theorem change (y : Row) (r : Int) (t : Nat) :
    frame (edit y r) t r=(!frame y t r) ∧ ∀ i>r,frame (edit y r) t i=frame y t i := by
  have f : Rightmost (edit y r) y r := by
    constructor
    · simp [edit,Phase.modify]
    intro i l
    simp [edit,Phase.modify,show i≠r by omega]
  have z := Ruler.front f t
  exact ⟨Bool.eq_not_of_ne z.1,z.2⟩

theorem shifted (f : Base x a p) (h : ∀ i≥r,frame y t i=x i)
    (v : 23*↑t+79<3*(a-r-183)) (b : 3*↑δ+6<2*(a-r-183)) :
    ∀ i,r≤i → i≤r+183 → frame y δ i=bit (p+(i-a)+40*↑δ-40*↑t) := by
  intro i u l
  by_cases m : δ<t
  · have w : ∀ j>r-1,frame (frame y δ) (t-δ) j=x j := by
      intro j e
      rw [←Ruler.add,Nat.add_sub_of_le (by omega),h _ (by omega)]
    rw [Reverse.earlier f w (by omega) _ (by omega) (by omega)]
    exact same (by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show t≤δ by omega)
  obtain ⟨c,q,g,d⟩ := Boundary.speed f k
  have z := Phase.agree f (Queue.Flare.Back.past g)
  rw [Ruler.add,Ruler.same h k _ u,frame,g _ (by omega)]
  exact same (by omega)

theorem enter {T : Nat} (g : Base (run x (T+δ)) (r+↑(T+δ:Nat)) p)
    (f : Base x a (p-40*↑(T+δ:Nat)+(a-r)))
    (h : ∀ i≥r,frame (edit (frame x T) r) t i=x i)
    (v : 23*↑t+79<3*(a-r-183)) (b : 3*↑δ+6<2*(a-r-183)) :
    Join (run x (T+δ)) (r+↑(T+δ:Nat)) p (p-40*↑T-40*↑t) := by
  have u := shifted f h v b
  have z := change (frame x T) r δ
  refine ⟨g,?_⟩
  intro i l
  rw [Nat.testBit_xor,read _ _ (by omega),
    show r+↑(T+δ:Nat)+↑i=r+↑i+↑(T+δ:Nat) by omega,
    ←show frame x (T+δ) (r+↑i)=run x (T+δ) (r+↑i+↑(T+δ:Nat)) from rfl,Ruler.add]
  have w := u (r+↑i) (by omega) (by omega)
  rw [same (j:=p-40*↑T-40*↑t+↑i) (by omega)] at w
  cases i with
  | zero => rw [Int.natCast_zero,Int.add_zero,z.1] at w
            rw [Int.natCast_zero,Int.add_zero,←w]
            simp
  | succ i =>
    rw [z.2 _ (by omega)] at w
    rw [show (1:Nat).testBit (i+1)=false by simp [Nat.testBit_succ],Bool.xor_false]
    exact w

end Splice
end Rule30.QueueVeto.FuseTrack
