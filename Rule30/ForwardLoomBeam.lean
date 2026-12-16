import Rule30.ForwardLoomSelvedgeTrim
import Rule30.QuickLibrarySteerBack
import Rule30.Cascade

/-! Send a finite spacetime region from one stationary station
through arbitrarily many further stationary stations. The last
one starts with exactly the target row, including both exteriors. -/
namespace Rule30.ForwardLoom.Beam
open HiddenTile.Fir (view view_run)
open Quick.Seven.Library.Steer.Back (repair restore)
open Rotor.Front.Pair.Compass (stock bit recover_left)
open Ruler (frame)

def space (w : Nat) := 101*2^(w+11)
def dist (w r : Nat) := space w*r
def cap (x : Row) (a : Int) := ∀j,a<j → x j=false
def source (y : Row) (w p : Nat) := repair (view y ↑(dist w p)) (dist w p) (-↑w-1) y
def Time (w p r : Nat) := dist w (p-r)
def loc (w r : Nat) (j : Int) := j-↑(dist w r)
def copy (x : Row) (w p r t : Nat) (j : Int) := run x (Time w p r+t) (loc w r j)

abbrev Bounded (y : Row) := cap y 10

theorem long (w : Nat) : w+11<space w := by
  have h : w+11<2^(w+11) := Nat.lt_two_pow_self
  unfold space
  omega

theorem phase (w r : Nat) : dist w r%101=0 := by
  rw [dist,space,Nat.mul_assoc,Nat.mul_mod_right]

theorem total (w : Nat) {r p : Nat} (l : r≤p) :
    Time w p r+dist w r=dist w p := by
  rw [Time,dist,dist,dist,←Nat.mul_add,Nat.sub_add_cancel l]

theorem length (w : Nat) {r : Nat} (h : 0<r) : w+11<dist w r := by
  have a := Nat.mul_le_mul_left (space w) h
  have z := long w
  unfold dist
  omega

variable {x y : Row} {w p r t : Nat} {a j : Int}

theorem cap.later (h : cap x a) (t : Nat) : cap (run x t) (a+↑t) := by
  intro i l
  have e := Cascade.ahead x a h t (a+↑t-i) (by omega)
  rwa [Cascade.frame,show a+↑t-(a+↑t-i)=i by omega] at e

theorem cap.send (g : cap x a) (w r t : Nat) (j : Int) (h : a+↑t-j<↑w+11) :
    run x (t+dist w r) (j+↑(dist w r))=run x t j := by
  have e (m u : Nat) (q : Int) (v : a+↑u-q<↑w+11) :
      run x (u+2^(w+11)*m) (q+↑(2^(w+11)*m:Nat))=run x u q := by
    induction m with
    | zero => simp
    | succ m ih =>
      have z := Cascade.prefix_period x a g (w+11) (u+2^(w+11)*m) (a+↑u-q) (by omega)
      rw [Nat.mul_succ,←Nat.add_assoc]
      rw [Cascade.frame,Cascade.frame,
        show a+↑(u+2^(w+11)*m+2^(w+11):Nat)-(a+↑u-q)=q+↑(2^(w+11)*m+2^(w+11):Nat) by omega,
        show a+↑(u+2^(w+11)*m:Nat)-(a+↑u-q)=q+↑(2^(w+11)*m:Nat) by omega] at z
      exact z.trans ih
  rw [dist,space,Nat.mul_comm 101,Nat.mul_assoc]
  exact e _ t j h

theorem arrives (g : Bounded y) (w p : Nat) :
    run (source y w p) (dist w p)=y ∧ cap (source y w p) (10-↑(dist w p)) := by
  have e (i : Int) (h : -↑w-1<i) : y i=run (view y ↑(dist w p)) (dist w p) i := by
    rw [view_run,view,Int.add_comm]
    have a := g.send w p 0 i (by omega)
    rwa [Nat.zero_add,run,eq_comm] at a
  obtain ⟨u,v⟩ := restore e
  refine ⟨u,fun i h => ?_⟩
  have z := v 0 (Nat.zero_le _) i (by omega)
  rw [run,run,view,g _ (by omega)] at z
  exact z

theorem transfer (g : Bounded y) (l : r≤p) (h : ↑t-↑w≤j) :
    copy (source y w p) w p r t j=run y t j := by
  obtain ⟨u,v⟩ := arrives g w p
  have e := total w l
  have b := v.send w r (Time w p r+t) (loc w r j) (by unfold loc;omega)
  rw [show Time w p r+t+dist w r=dist w p+t by omega,
    loc,Int.sub_add_cancel,run_add,u] at b
  exact b.symm

theorem west (g : Bounded y) (b : Int) (h : ∀j,j<b → y j=Selvedge.background j)
    (w p : Nat) (j : Int) (l : j<b-25*↑(dist w p)) :
    source y w p j=Selvedge.background j := by
  have e := recover_left (view (source y w p) (-16)) (dist w p) (b+16-↑(dist w p))
  have z : ∀i : Int,i<b+16-↑(dist w p) →
      frame (view (source y w p) (-16)) (dist w p) i=stock (dist w p) i := by
    intro i v
    rw [frame,view_run,view,(arrives g w p).1,h _ (by omega),Selvedge.background,stock,stock]
    have := phase w p
    apply bit.same
    omega
  have u := e z (j+16) (by omega)
  rwa [view,show (-16:Int)+(j+16)=j by omega] at u

end Rule30.ForwardLoom.Beam
