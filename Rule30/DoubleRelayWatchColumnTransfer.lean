import Rule30.DoubleRelayWatchColumnBorrow

/-!
The new installation is exactly a lower patch of the translated
two-counter board. At and above the bank, all future cells agree.
An inverse solver can install the patch using a fixed dummy
continuation instead of computing the terminal borrow.
-/
namespace Rule30.Two.Feedback.Five.Watch.Window.Rig
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare
open Rule30.Quick.Seven.Library.Steer.Back (repair)
open Recurrent

def donor (c : Rig) (a y : Nat) (q : Bool) : Row :=
  fun j => Clock.input c.layout a y q (j-(-c.offset))

def boundary (c : Rig) (y : Nat) := pin c.age-↑(c.time (y+1))

variable (c : Rig) (a y : Nat) (q : Bool)

theorem aperture : c.boundary y=c.site-↑y-1-22*↑c.w := by
  unfold boundary site center time;omega

theorem kept (j : Int) (h : c.boundary y≤j) :
    c.input a y q j=c.donor a y q j := by
  rw [donor,form,Clock.form _ _ _ (c:=c.layout) rfl,board,Layout.board,
    Layout.head,Clock.duration (c:=c.layout) rfl,offset,edge]
  rw [aperture] at h
  rw [show j-(-(c.layout.station-c.site))-(c.layout.station-↑(y+1:Nat))=
      j-(c.site-↑(y+1:Nat)) by omega]
  exact c.preserved _ _ _ _ (by unfold band;omega)

theorem moving (u : Nat) (j : Int) (h : c.boundary y+u≤j) :
    run (c.input a y q) u j=run (Clock.input c.layout a y q) u (j+c.offset) := by
  have e : run (c.input a y q) u j=run (c.donor a y q) u j :=
    light_cone (fun i hi _ => c.kept _ _ _ i (by omega))
  rw [e]
  unfold donor
  rw [translate,Int.sub_neg]

theorem replace (fit : a<2^c.w) (v : Row)
    (p : ∀ i≥c.boundary y, c.input a y q i=v i) :
    c.input a y q=Key.load v (c.time (y+1)) (index c.age) true := by
  let x := c.input a y q
  let t := c.time (y+1)
  let n := index c.age
  let z := Key.load v t n true
  have e : ∀ i≥c.boundary y, x i=z i := by
    intro i hi
    exact (p i hi).trans (Key.saved v t n true 0 i (by
      unfold boundary pin at hi;unfold n t;omega)).symm
  have b : Blank z := by
    obtain ⟨k,f⟩ := c.inputBlank a q y
    exact ⟨max k (c.boundary y),fun i hi => (e i (by omega)).symm.trans (f _ (by omega))⟩
  have g : Key.Open (run x t) n true := by
    unfold x
    rw [form]
    exact (c.release _ _ _ fit).1
  apply Blank.unique (c.inputBlank a q y) b (t:=t)
  change run x t=run z t
  funext j
  by_cases h : j<Key.tap n
  · exact (Key.extend g j h).trans (Key.extend (Key.opens v t n true) j h).symm
  exact light_cone (fun i hi _ => e i (by unfold boundary pin;unfold t n at *;omega))

theorem dummy (fit : a<2^c.w) :
    c.input a y q=repair (c.donor a y q) (c.time (y+1))
      (pin c.age-1) (Key.stencil (index c.age) true) := by
  rw [c.replace a y q fit _ (c.kept a y q),show c.time (y+1)=c.time y+1 by unfold time;omega,
      Key.prepare]
  rfl

end Rule30.Two.Feedback.Five.Watch.Window.Rig
