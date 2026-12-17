import Rule30.GridDelayOrder

/-!
Only a two-tick local gate is needed at a candidate crossing.
The four western cells are 1000. A cold leading bit is high and
the active leading bit is low. The gate writes its complement.
-/
namespace Rule30.Grid.DelayWord.Order
open ForwardLoom ForwardLoom.Weave
open Ruler (frame)
open Drift (lap route ray)

def tick (k : Nat) := 699+37740*k
def whereAt (k : Nat) : Int := 697-11364*↑k

theorem now (x u : Word) (h : x.length=u.length) (j t : Nat)
    (a : t≤eta x u j) (p : (17+t)%34=2) :
    frame (native x u) t (ray j)=false ↔ t=eta x u j := by
  have f := (complete x u h j).first (native_blank x u _ (Int.le_refl _))
  obtain ⟨w,q,r⟩ := time x u h j
  rw [w,r] at f
  by_cases b : t=eta x u j
  · exact iff_of_true (by rw [b,f.2.1]) b
  rw [f.1 _ (by omega),pair,show (17+offset (program (stage x u j))+t)%34=2 by omega]
  exact iff_of_false (by decide) b

theorem ready (x u : Word) (h : x.length=u.length) (j t : Nat)
    (a : t≤eta x u j) (p : (17+t)%34=2) :
    HiddenTile.Strip (frame (native x u) t) (ray j-4) 4 1 := by
  have n := complete x u h (j+1)
  rw [stage,route,←List.append_assoc,show program (code x u++route j++lap)=
    program (stage x u j)++program lap from List.flatMap_append] at n
  obtain ⟨w,q,r⟩ := time x u h j
  have f := suffix n.1
  rw [w] at f
  have z : Cold (native x u) (ray j) 17 (program lap) := f.adjust (by omega)
  have c := z.wait (t:=t) fun v hv => by
    have m := (complete x u h j).idle (t:=v) (native_blank x u _ (Int.le_refl _)) (by omega)
    rw [w,pair,show (17+offset (program (stage x u j))+v)%34=(17+v)%34 by omega] at m
    exact m
  rw [show program lap=Block.turn::program (tests true 7++tests false 5++[none]) from rfl,
    Cold] at c
  intro i l
  have m := c.1 (1238+i) (by change 1238+i<1242;omega)
  rw [field,p,show span Block.turn=1242 from rfl,
    show ray j-↑(1242:Nat)+↑(1238+i)=ray j-4+↑i by omega] at m
  rw [m,←Nat.testBit_shiftRight,
    show wall Block.turn 2>>>1238=1 by decide +kernel]

theorem gate {y : Row} {r : Int} (h : HiddenTile.Strip y (r-4) 4 1) :
    frame y 2 (r-4)=(!y r) := by
  have a := h 0 (by decide)
  have b := h 1 (by decide)
  have c := h 2 (by decide)
  have d := h 3 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at a
  rw [show r-4+↑(1:Nat)=r-3 by omega] at b
  rw [show r-4+↑(2:Nat)=r-2 by omega] at c
  rw [show r-4+↑(3:Nat)=r-1 by omega] at d
  rw [frame,show r-4+↑(2:Nat)=r-2 by omega,run,step,run,step,step,step]
  simp only [run,show r-2-1=r-3 by omega,show r-2+1=r-1 by omega,
    show r-3-1=r-4 by omega,show r-3+1=r-2 by omega,
    show r-1-1=r-2 by omega,Int.sub_add_cancel,a,b,c,d]
  cases y r <;> rfl

theorem one_cell {y : Row} {r : Int} (h : HiddenTile.Strip y (r-4) 4 1) (b : Bool) :
    frame (replace y r b) 2 (r-4)=(!b) := by
  have z : HiddenTile.Strip (replace y r b) (r-4) 4 1 := by
    intro i l
    rw [replace,if_neg (by omega)]
    exact h i l
  rw [gate z,replace,if_pos rfl]

theorem crossing (x u : Word) (h : x.length=u.length) (k : Nat) (d : distance x.length≤k)
    (s : firstSlot x.length+pack u≤k+number x) :
    run (row x u) (tick k+2) (whereAt k)=true ↔ firstSlot x.length+pack u=k+number x := by
  let j := k-distance x.length
  have e : eta x u j + 34*(firstSlot x.length+pack u)=tick k+34*(k+number x) := by
    have a := (sum x u h).1
    unfold eta tick j firstSlot distance
    unfold distance at d
    omega
  have l : tick k≤eta x u j := by omega
  have p : (17+tick k)%34=2 := by unfold tick;omega
  have a := ready x u h j _ l p
  have b : move x.length+whereAt k=ray j-4+↑(tick k+2) := by
    unfold move whereAt ray tick j
    omega
  rw [row,shifted,b,←frame,Ruler.add,gate a,Bool.not_eq_true',now x u h j _ l p]
  omega

end Rule30.Grid.DelayWord.Order
