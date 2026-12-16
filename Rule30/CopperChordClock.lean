import Rule30.CopperChordBase

/-! The load age is determined by the split physical tape, including its first bit at site 2. That site is the actual rank-one tap of the live unretimed parser. -/
namespace Rule30.Copper.Chord
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)
open Carillon.Token
open Coda (Same)
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open Flare.Focus.Path (state live)
open Binary (age elapsed)
open Diagonal.Packets.Spatial (Determined)


set_option Elab.async false
namespace Head
variable (d : Head) (q : Key) (b : Bool)

theorem power : d.refClock.P=2^Dial.Seal.order d.p d.w := rfl

def clock : Clock where
  x := d.row q b
  d := d.refClock.d
  P := d.refClock.P
  E := age 0 (b::d.w)
  B j := Coda.find (d.row q b) d.refClock.d 0 q.reach (Dial.Seal.order d.p d.w+j)
  H := d.stable q b
  L j := by
    have h := (d.stable q b).mul (2^j)
    rw [Nat.mul_comm,d.power,←Nat.pow_add] at h
    rw [d.power,←Nat.pow_add]
    exact lower q b d.east _ h

theorem tap : (d.clock q b).tap 1=2 := by
  rw [←d.placed]
  apply ((d.clock q b).change _).unique
  exact GuardMeet.transfer (d.refClock.change _) (fun i l =>
    right _ _ _ _ (by rw [d.placed] at l;exact l))

theorem literal (i : Int) (h : d.refClock.d≤i) :
    d.row q b i=d.base.board (i-d.shift) :=
  right q b d.east i (by have := d.upper;omega)

theorem loaded : Binary.Loaded (d.clock q b) d.p := by
  apply Eq.trans _ d.base.loaded
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  change d.row q b (d.refClock.d+↑i.val)=d.base.board (d.base.origin+↑i.val)
  rw [d.literal _ _ _ (by omega),show d.refClock.d=d.base.origin+d.shift from rfl]
  congr 1
  omega

def tape (x : Row) :=
  x 2 :: List.ofFn fun i : Fin d.w.length => x (d.refClock.d+↑(Fast.raw d.p).length+↑i.val)

theorem input : d.tape (d.row q b)=b::d.w := by
  rw [tape,row,pin]
  apply congrArg (List.cons b)
  apply Eq.trans _ d.base.input
  unfold Dial.Seal.Layout.tape
  apply congrArg List.ofFn
  funext i
  change d.row q b _=d.base.board (d.base.origin+↑(Fast.raw d.p).length+↑i.val)
  rw [d.literal _ _ _ (by omega),show d.refClock.d=d.base.origin+d.shift from rfl]
  congr 1
  omega

theorem blank (i : Int) (h : d.base.bound+d.shift≤i) : d.row q b i=false := by
  rw [d.literal _ _ _ (by
    rw [show d.refClock.d=d.base.origin+d.shift from rfl]
    unfold Dial.Seal.Layout.bound at h;omega)]
  exact d.base.upper _ (by omega)

def visit (k : Nat) := d.refClock.P*Binary.elapsed d.p (b::d.w) k

theorem read (k : Nat) (g : live d.p (b::d.w) (k+1)) :
    let y := frame (d.row q b) (d.visit b k)
    let c := d.clock q b
    (∀j w,Binary.parse c (Fast.raw d.p).length y j w=true ↔
      k=j ∧ w=(Flare.Focus.Path.state d.p (b::d.w) k).tape) ∧
    (∃t,0<t ∧ (∀i,Binary.Move c (Fast.shape d.p) y i ↔ i=t) ∧
      d.visit b k+c.P*t=d.visit b (k+1)) := by
  obtain ⟨_,e,m⟩ := Binary.reaches (c:=d.clock q b) rfl (k:=k)
    (p:=d.p) (w:=b::d.w) (fun i l => g i (by omega))
  obtain ⟨_,_,t,p,f,a,_⟩ := Binary.move (d.loaded q b) rfl g
  exact ⟨Binary.parsed _ e m,t,p,f,by
    change d.visit b k+d.refClock.P*t=d.visit b (k+1)
    rw [visit,visit,←Nat.mul_add,a]⟩

theorem contact : d.visit b 0=0 ∧ d.row q b ((d.clock q b).tap 1)=b ∧
    Binary.parse (d.clock q b) (Fast.raw d.p).length (d.row q b) 0 (b::d.w)=true := by
  have a : d.visit b 0=0 := by simp [visit,Binary.elapsed,Flare.Focus.Path.state,iterateSource,CTS.initial]
  have e : live d.p (b::d.w) 1 := by
    intro i l
    obtain rfl : i=0 := by omega
    exact List.cons_ne_nil _ _
  have p := ((d.read q b 0 e).1 0 (b::d.w)).mpr ⟨rfl,rfl⟩
  rw [a,Ruler.origin] at p
  exact ⟨a,by rw [d.tap,row,pin],p⟩

end Head

end Rule30.Copper.Chord
