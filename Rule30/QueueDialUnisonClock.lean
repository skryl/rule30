import Rule30.QueueDialUnisonMount

/-! Command zero may have a finite prehistory. On the entered
row the entire Binary simulation runs with one fixed odd dilation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Unison
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
open Collision (machine input now late price strobe tail q Wire sample)
set_option maxRecDepth 4096

namespace Rate
variable (r : Rate) (n : Nat) (b : Bool) (u : Nat)
def init := run (r.seed n b u) r.offset
def ray := r.origin n b u+↑r.offset
def header := r.ray n b u+Collision.height n b

theorem level : 0<r.header n b u := by
  have := Collision.elevated n b
  have z : 0<r.origin n b u := (r.cable n b u).positive
  unfold header ray;omega

theorem bottom :
    let s := r.cable n b u
    Lower (r.init n b u) 0 (4+(s.links-(s.contact-r.offset))) := by
  let s := r.cable n b u
  have l : r.offset≤s.contact := by
    have g : s.time=r.offset+r.stride*strobe b (late n) := rfl
    unfold Wire.contact;omega
  have z : Lower (run (r.init n b u) (s.contact-r.offset)) s.hub 4 := by
    rw [init,r.assembled,←run_add,Nat.add_sub_of_le l]
    exact (s.panel b).1
  have e := Coupler.downstream (Copper.rewound z) (s.links-(s.contact-r.offset))
  rwa [show s.hub-41*↑(s.contact-r.offset:Nat)-41*↑(s.links-(s.contact-r.offset):Nat)=0 by
    have := s.safe;unfold Wire.hub;omega] at e

theorem stage (i : Int) (l : r.ray n b u<i) :
    frame (r.init n b u) (r.stride*strobe b 5) i=
      Collision.bankRow n b (i-r.ray n b u) := by
  unfold ray at l
  have h := r.old n b u (i-↑r.offset) (by omega)
  rw [frame,loss,date,Int.natCast_add,show i-↑r.offset+(↑r.offset+↑(r.stride*strobe b 5))=
    i+↑(r.stride*strobe b 5) by omega,show i-↑r.offset-r.origin n b u=i-r.ray n b u by unfold ray;omega,
    r.aligned _ _ _ (by unfold ray;omega)] at h
  rw [frame,init,←run_add];exact h

theorem literal (i : Int) (l : r.header n b u≤i) :
    r.init n b u i=q.base (i-r.header n b u) := by
  let d := -r.header n b u
  have g : Edge.Finite q.base := ⟨↑q.width,fun j h => q.north j (Int.le_of_lt h)⟩
  rw [show i-r.header n b u=d+i by unfold d;omega]
  change _=Copper.place q.base d i
  have e : Edge.Finite (r.init n b u) := (r.finite n b u).run _
  refine Edge.previous e (Copper.Atlas.translated g d)
    (t:=r.stride*strobe b 5) ?_ i l
  intro j k
  have y := Collision.elevated n b
  have z : r.ray n b u+Collision.height n b≤j := k
  have f : 0≤d+j := by unfold d header;omega
  rw [r.stage n b u _ (by omega),Collision.top n b _ (by omega),Copper.Atlas.shiftFrame,
    show j-r.ray n b u-Collision.height n b=d+j by unfold d header;omega,
    stride,Collision.tickSize.symm,Nat.mul_assoc]
  exact (q.clock.fixed _ _ f).symm

def base : Clock where
  x := r.init n b u
  d := r.header n b u
  P := Collision.period
  E := age 0 (input b)
  B j := Copper.locate (r.init n b u) (r.header n b u) 0 (Collision.period*2^j)
  H i h := by
    let d := -r.header n b u
    have z (j : Int) (l : r.header n b u≤j) :
        r.init n b u j=Copper.place q.base d j := by
      rw [r.literal n b u _ l,Copper.place,show d+j=j-r.header n b u by unfold d;omega]
    rw [Ruler.same z _ _ h,z _ h,Copper.Atlas.shiftFrame,Copper.place]
    exact q.returns _ (by unfold d;omega)
  L j := Copper.found (r.bottom n b u) (Int.le_of_lt (r.level n b u)) (q.dyad j)

theorem risen (j : Nat) :
    Rightmost (frame (r.init n b u) (r.stride*2^j)) (r.init n b u) ((r.base n b u).tap j) := by
  rw [stride,←Collision.tickSize,Nat.mul_comm Collision.period,Nat.mul_assoc]
  exact Copper.Fuse.oddChange ((r.base n b u).change j) r.odd

def clock : Clock where
  x := r.init n b u
  d := r.header n b u
  P := r.stride
  E := age 0 (input b)
  B := (r.base n b u).distance
  H i h := by
    rw [stride,←Collision.tickSize]
    exact (r.base n b u).fixed _ _ h
  L j := (r.risen n b u j).1

theorem table : Binary.Loaded (r.clock n b u) machine := by
  rw [Binary.Loaded,Binary.table]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i _ h
  rw [List.getElem_ofFn]
  change r.init n b u (r.header n b u+↑i)=_
  rw [r.literal n b u _ (by omega),show r.header n b u+↑i-r.header n b u=↑i by omega,
    Copper.GuardFork.Socket.base,if_neg (by omega),show ((↑i:Int)).toNat=i by omega]
  change ((Fast.raw machine)[i]?).getD false=_
  rw [List.getElem?_eq_getElem h];rfl

theorem advance (i : Nat) :
    let c := r.clock n b u
    let t := strobe b i
    let z := now b i
    Binary.State c z t ∧ Binary.parse c q.width (c.row t) i z.tape=true ∧
      ∃ k,0<k ∧ (∀d,Binary.Move c (Fast.shape machine) (c.row t) d ↔ d=k) ∧
        t+k=strobe b (i+1) ∧ Binary.State c (CTS.next z) (t+k) :=
  Binary.move (r.table n b u) rfl (Collision.infinite b _)

theorem physical (j : Nat) (i : Int) :
    (r.clock n b u).row (strobe b j) i=
      run (r.seed n b u) (r.date b j) (i+↑(r.stride*strobe b j)) := by
  rw [date,run_add];rfl

end Rate
end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Unison
