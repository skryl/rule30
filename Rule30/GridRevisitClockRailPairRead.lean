import Rule30.GridRevisitClockRailPairWindow

/-!
A single fixed column returns the count, with no count in the
installer. The first high-to-low witness identifies one of the
disjoint 1,530-tick intervals. The numerical decoder is external.
-/
namespace Rule30.Grid.Revisit.ClockRail.Pair
open Cap
open HiddenTile.Restart (Past Bar)
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6500
set_option exponentiation.threshold 1500

variable {x y : Row} {w p r t m : Nat}
open Machine (Cmd Safe value)
variable {u v : List Cmd} {b : Bool} {z : Nat}

def limit (m z : Nat) := finish (218*m) (218*z+44)-1913
def read (m z t : Nat) := z-(limit m z-t)/10695
def counter (u : List Cmd) := board 218 (218*u.length+44) u false

theorem time (h : Safe 0 u) (l : value 0 u≤z) :
    ∃t,First (board 218 (218*z+44) u false) t ∧
      t≤limit u.length z-10695*(z-value 0 u) ∧
      limit u.length z-10695*(z-value 0 u)<t+1530 := by
  obtain ⟨t,g,a,q⟩ := window (layout (218*u.length) (218*z+44))
    (delivers h 218 (218*z+44) false) (j:=z-value 0 u) (by omega)
  exact ⟨t,by rw [board,base,size];exact g,a,q⟩

theorem output (h : Safe 0 u)
    (f : First (board 218 (218*z+44) u b) t) :
    b=false ∧ read u.length z t=value 0 u := by
  obtain ⟨e,l⟩ := (test h z b).mp f.1.detect
  subst b
  obtain ⟨r,g,w,v⟩ := time h l
  have eq : t=r := by
    by_cases m : t<r
    · exact False.elim (g.2 t m f.1)
    by_cases k : r<t
    · exact False.elim (f.2 r k g.1)
    omega
  refine ⟨rfl,?_⟩
  have a := g.1.1
  unfold read
  omega

theorem bound (i : Nat) (u : List Cmd) : value i u ≤ i+u.length := by
  induction u generalizing i with
  | nil => exact Nat.le_refl _
  | cons c u ih =>
    rw [value,List.length_cons]
    have b := ih (Machine.step i c)
    rcases c with ⟨_|_,_|_⟩ <;> simp only [Machine.step,Bool.toNat_true,Bool.toNat_false] at * <;> omega

theorem result (h : Safe 0 u) :
    (∃t,First (counter u) t) ∧ ∀t,First (counter u) t → read u.length u.length t=value 0 u := by
  have l := bound 0 u
  obtain ⟨t,g,_⟩ := time (z:=u.length) h (by omega)
  exact ⟨⟨t,g⟩,fun _ w => (output h (z:=u.length) (b:=false) w).2⟩

theorem exterior (l c : Nat) (u : List Cmd) (b : Bool) :
    Past (board l c u b) (-927-4*↑(finish (l*u.length) c)) ∧
    ∀i : Int, ↑(start (l*u.length) c)-2≤i → board l c u b i=false := by
  rw [board,base,size]
  refine ⟨Cap.past _ _ _,fun i h => ?_⟩
  rw [close,if_neg (by omega),Machine.board,if_neg (by omega)]

theorem shared (l c : Nat) (u v : List Cmd) (b d : Bool) (e : u.length=v.length)
    (i : Int) (h : i< -231-↑(finish (l*u.length) c)) :
    board l c u b i=board l c v d i := by
  rw [board,base,board,base,size,size,←e,close,if_pos h,close,if_pos h]

end Rule30.Grid.Revisit.ClockRail.Pair
