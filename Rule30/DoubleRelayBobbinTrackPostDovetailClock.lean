import Rule30.DoubleRelayBobbinTrackPostDovetailLimit

/-! All earlier fresh pulses survive on the same unbounded west. A logarithmic stage bound certifies a changed ray for every proposed positive period. The clock therefore needs no input-dependent western completion. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open Resume (Record)
open ForwardLoom.Spur (heads)
set_option Elab.async false

namespace Service
variable {α : Type} (s : Service α)

theorem exponential (n : Nat) : 2^n≤(s.tile n).stop+1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have q := (s.progress n).1
    rw [Nat.pow_succ]
    omega

def pulse (T : Nat) := s.tile (T.log2+1)

theorem enough (T : Nat) : T≤(s.pulse T).stop := by
  have h := s.exponential (T.log2+1)
  have e : T<2^(T.log2+1) := Nat.lt_log2_self
  unfold pulse
  omega

/-- The reserved marker and its guard survive even on a continuation
which was never assigned any service. -/
theorem guard (east : Row) (T : Nat) :
    s.sheet east (s.pulse T).edge=true ∧
    ∀j : Int,(s.pulse T).edge-2*↑T≤j → j<(s.pulse T).edge → s.sheet east j=false := by
  have h := s.enough T
  have g (i : Int) (l : (s.pulse T).limit≤i) :
      (s.pulse T).cord east i=s.sheet east i := s.fixed _ _ i l
  constructor
  · rw [←g _ (by unfold Tile.limit;omega)]
    exact ((s.pulse T).marker east).1
  intro j l v
  rw [←g _ (by unfold Tile.limit;omega)]
  exact ((s.pulse T).marker east).2 _ v

theorem fresh (east : Row) {T : Nat} (p : 0<T) :
    Ruler.frame (s.sheet east) T ((s.pulse T).edge-2*↑T)≠
      s.sheet east ((s.pulse T).edge-2*↑T) := by
  have b := s.enough T
  have e : (s.pulse T).limit≤(s.pulse T).edge-2*↑T := by unfold Tile.limit;omega
  have g : ∀i≥(s.pulse T).limit,(s.pulse T).cord east i=s.sheet east i :=
    s.fixed _ east
  rw [←Ruler.same g T _ e,←g _ e]
  exact (s.pulse T).fresh _ p

theorem aperiodic (a : Int) {p : Nat} (h : 0<p) :
    ∃i<a,s.west i≠s.west (i-↑p) := by
  let T := p+(-a).toNat
  have g := s.guard (fun _=>false) T
  have k := s.enough T
  refine ⟨(s.pulse T).edge,by unfold Tile.edge;unfold T at k ⊢;omega,?_⟩
  unfold west
  rw [g.1,g.2 _ (by unfold T;omega) (by omega)]
  decide

def rawClock (east : Row) (P : Nat) (hp : 0<P)
    (ret : ∀i≥(38:Int),Ruler.frame east P i=east i) : Clock where
  x := s.sheet east
  d := 38
  P := P
  E := 0
  B j := 923+(s.pulse (P*2^j)).stop+2*(P*2^j)
  H i l := by
    have v : ∀j≥(38:Int),s.sheet east j=east j :=
      fun j e => (s.tile (-j).toNat).header _ j e
    rw [Ruler.same v _ _ l,ret i l,v i l]
  L j := by
    rw [show (38:Int)-↑(923+(s.pulse (P*2^j)).stop+2*(P*2^j):Nat)=
      (s.pulse (P*2^j)).edge-2*↑(P*2^j:Nat) by unfold Tile.edge;omega]
    exact s.fresh east (Nat.mul_pos hp (Nat.two_pow_pos j))

def clock (a : α) := s.rawClock (s.east a) (s.period a) (s.positive a) (s.returns a)

theorem commands (a : α) (i : Nat) :
    Reader.bit (s.clock a) s.source (s.payload a) i=heads s.source (s.payload a) i :=
  Reader.read _ (s.ongoing a) i

theorem moving (a : α) {i j : Nat} (l : i<j) :
    Reader.tick (s.clock a) s.source (s.payload a) i<
      Reader.tick (s.clock a) s.source (s.payload a) j ∧
    Reader.pin (s.clock a) s.source (s.payload a) i<
      Reader.pin (s.clock a) s.source (s.payload a) j :=
  Reader.ordered _ (s.ongoing a) l

end Service

end Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
