import Rule30.CompassGrowthCounterTableLaunch

/-!
At each launch one unary gap gives the selected register. All
header fields are recovered from the occupied edge of this same
finite row. A larger observation bound makes no difference.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table
open Scale.Fresh (Ready)

variable {k : Nat} (p : Program k)

structure Fits (c : State k) (u : Window) (i : Int) : Prop where
  ready : Ready u.data (-(u.width:Int))
  pc : (u.field k).pc k=c.pc
  sum : (u.field k).total=total c
  interior : -(u.width:Int)<(u.field k).ray
  negative : i<0
  tip : (u.field k).tip k u.width=i
  marker : Pulse.Path u.data (u.field k).ray i true
  clear : u.data (u.field k).ray=false
  near : i-(u.field k).ray≤↑(u.field k).distance
  size : i-(u.field k).ray=2*↑(amount p c)+1 ∨ i-(u.field k).ray=2*↑(amount p c)+2

def Holds (c : State k) (u : Window) := ∃ i, Fits p c u i

variable {z : Row} {w : Nat}

theorem ready (h : Ready z (-(w:Int))) (c : State k) :
    Ready (launch p z w c).data (-↑(launch p z w c).bound) := by
  have e := h.after (waitFor p z w c)
  rw [show -(w:Int)-2*↑(waitFor p z w c)= -(↑(w+2*waitFor p z w c:Nat):Int) by omega] at e
  exact e

theorem placed (h : Ready z (-(w:Int))) (c : State k) :
    Holds p c (launch p z w c) := by
  let d := distance z w k (total c)
  let q := track h k (total c)
  let u := launch p z w c
  let a := amount p c
  let f := finish d
  let i := -(w:Int)-2*↑(f-a)
  let r := -(w:Int)-↑d
  have o : a≤total c := bounds p c
  have l : 2*total c+4<d := (enough h k _).1
  have hi : d<2*pulse k w (total c) := (enough h k _).2.1
  have date := duration p h c
  have z0 : Ready u.data (-(u.bound:Int)) := ready p h c
  have w0 : u.width=u.bound := measured z0 (Nat.le_refl _)
  have edge : -(u.bound:Int)<r := by
    change -(↑(w+2*waitFor p z w c:Nat):Int)< -(w:Int)-↑d
    have := date.1
    omega
  have b : u.field k=⟨w,c.pc.val,total c,d⟩ := by
    rw [Window.field,w0];exact date.2
  have j : q.ray 0=r := by
    unfold r d
    rw [calibration h];rfl
  have t : q.d.tip (f-a)=i := rfl
  have m : Stop.Live q u.data false (f-a) := contact p h c
  have v : (u.field k).ray=r := by rw [b];rfl
  have v1 : (u.field k).distance=d := by rw [b]
  refine ⟨i,⟨by rw [w0];exact z0,?_,by rw [b],?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [b,Header.pc]
    simp [Nat.mod_eq_of_lt c.pc.isLt]
  · rw [v,w0];exact edge
  · unfold i f finish;omega
  · rw [b,w0]
    let u0 := radix k w (total c)
    let n := u0*pack u0 c.pc.val (total c) d
    change -(↑(w+2*(n+(f-a)):Nat):Int)+2*↑n= -(w:Int)-2*↑(f-a)
    omega
  · rw [v,←j,←t];exact m.1
  · rw [v,←j];exact m.2.1
  · clear t;rw [v,v1];unfold i r;omega
  rw [v];unfold i r f finish a at *;omega

variable {p} {u : Window} {i : Int} {c : State k}

theorem Fits.resize (g : Fits p c u i) {n : Nat} (h : u.width≤n) :
    Fits p c ⟨u.data,n⟩ i := by
  let v : Window := ⟨u.data,n⟩
  have e : v.width=u.width := measured g.ready h
  have f : v.field k=u.field k := by rw [Window.field,e,Window.field]
  change Fits p c v i
  constructor <;> first
    | rw [e];exact g.ready
    | rw [f];exact g.pc
    | rw [f];exact g.sum
    | rw [e,f];exact g.interior
    | exact g.negative
    | rw [e,f];exact g.tip
    | rw [f];exact g.marker
    | rw [f];exact g.clear
    | rw [f];exact g.near
    | rw [f];exact g.size

theorem Fits.gap_eq (g : Fits p c u i) :
    let a := u.field k
    a.ray+↑(gap u.data a)+1=i ∧ gap u.data a/2=amount p c := by
  let a := u.field k
  let n := (i-a.ray-1).toNat
  have f : a.ray<i := g.marker.order
  have v : i-a.ray≤↑a.distance := g.near
  have e : gap u.data a=n := by
    apply Tally.found (by change n≤a.distance;unfold n;omega)
    · rw [show a.ray+1+↑n=i by unfold n;omega];exact g.marker.first
    intro j hj
    exact g.marker.gap (a.ray+1+↑j) (by change a.ray<_;omega) (by unfold n at hj;omega)
  have b : i-a.ray=2*↑(amount p c)+1 ∨ i-a.ray=2*↑(amount p c)+2 := g.size
  change a.ray+↑(gap u.data a)+1=i ∧ gap u.data a/2=_
  rw [e]
  unfold n;omega

theorem Holds.readout (h : Holds p c u) : read p u=c := by
  obtain ⟨i,g⟩ := h
  rw [read,g.pc,g.sum,g.gap_eq.2,unpacked]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table
