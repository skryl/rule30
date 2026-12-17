import Rule30.TrackLyricWestProbeTapsWrite

/-! The finite scans' input, output and timing bounds on a real
nonempty command of the complete Queue. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Stretch (high exponent dyadic)
set_option Elab.async false
set_option maxHeartbeats 1650000
set_option maxRecDepth 1550

variable {p : CTS.Program} {w v : Word} {s m k t : Nat} {a : Bool}

def levelAt (p : CTS.Program) (N k : Nat) := depth p N k+1
def ageAt (p : CTS.Program) (w : Word) (k t : Nat) := 3*high (observed p w k t)

theorem levelEq (p : CTS.Program) (N k : Nat) :
    levelAt p N k=exponent p+3*level p N k := by
  have h : 0<exponent p := by unfold exponent;omega
  unfold levelAt depth
  omega

theorem cycleLength (p : CTS.Program) (N k : Nat) :
    2^(levelAt p N k+1)=epoch p N k := by
  rw [span,levelAt,Nat.pow_succ,Nat.pow_succ];omega

theorem shape (o : opening p w k t) (i : 0<k) (l : large p w k) :
    high (observed p w k t)=2^levelAt p w.length k+
      (2^exponent p*(Queue.body w+1+scale k (line p w k))+1) := by
  rw [actual o i l,levelEq,Nat.pow_add,Nat.pow_mul,Nat.mul_add,block]
  rw [show (2:Nat)^3=8 by rfl,Nat.add_assoc]

def visit (o : opening p w k t) (i : 0<k) (l : large p w k)
    (e : line p w k=a::v) : Visit p (ageAt p w k t) (levelAt p w.length k) where
  w := w
  v := line p w k
  k := k
  n := Empty.tailAt p w k
  h := Queue.body w+1+scale k (line p w k)
  H := high (observed p w k t)
  a := a
  age := rfl
  late := by rw [ageAt,shape o i l];omega
  form := shape o i l
  rank := rfl
  live := by rw [Probe.reading (p:=p) (w:=w) (k:=k) rfl,e,List.head?_cons]
  pos := i
  more := by rw [Empty.tailAt,e,List.length_cons];omega
  room := by have := size i p w;rw [levelEq];omega
  lower := by
    rw [Empty.tailAt]
    have y := West.range k (line p w k)
    omega
  upper := Nat.lt_of_not_ge (fun h => by
    have := (Stretch.band l).2.mp h;rw [e] at this;contradiction)

theorem delta (y : Visit p s m) :
    y.delta=period p*(Queue.skip (3*y.k) y.a+
      8^y.n*Queue.body (Queue.production p (3*y.k) y.a)) := by
  have h : Queue.skip (3*y.k) y.a=2^(3*y.k)*small y.card := by
    rw [Queue.skip,Nat.pow_succ,small,Visit.card]
    dsimp only
    split <;> omega
  have a : y.last+1=exponent p+3*y.n := by have := y.more;unfold Visit.last;omega
  have b : amount y.card=Queue.body (Queue.production p (3*y.k) y.a) := rfl
  rw [Visit.delta,h,a,b,Visit.head,Nat.pow_succ',Nat.pow_add,
    Nat.pow_add 2 (exponent p) (3*y.n),Nat.pow_mul 2 3 y.n,show 2^3=(8:Nat) by rfl,
    (dyadic p).1,Nat.mul_add]
  congr 1
  · simp only [Nat.mul_assoc]
  ac_rfl

theorem actualDelay (o : opening p w k t) (i : 0<k) (l : large p w k)
    (e : line p w k=a::v) :
    (visit o i l e).delta=period p*Queue.cost p (3*k) a v := by
  rw [delta]
  dsimp only [visit]
  rw [Queue.cost,Queue.limit,Empty.tailAt,e,List.length_cons,
    show 3*k+3+3*v.length=3*(k+(v.length+1)) by omega,Nat.pow_mul]

theorem travelBound (o : opening p w k t) (i : 0<k) (l : large p w k) :
    let s := ageAt p w k t
    let m := levelAt p w.length k
    let A := epoch p w.length k
    A<s ∧ s+4*site m<4*A := by
  obtain ⟨d,b⟩ := Ferry.height o i l
  unfold interval at d b
  dsimp only [ageAt,levelAt]
  rw [span,site]
  have := Nat.two_pow_pos (depth p w.length k)
  omega

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
