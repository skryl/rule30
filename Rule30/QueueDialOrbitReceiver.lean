import Rule30.QueueDialOrbitStream

/-! The scout sends the local pair of bits east every fourth tick
after contact. The stationary receiver gets the first message at 7d
and subsequent messages six ticks apart. No date is sent. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Orbit
open Pulse (Word)
open Gong (release)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

abbrev PairBits := Bool × Bool

variable (x : Row) (d : Nat)

theorem side (a : Nat) :
    Kite.bit (localRow x d) a (2*(4*a))=run x (4*a) (-↑(d+west (4*a):Nat)) ∧
    Kite.bit (localRow x d) a (2*(4*a)+1)=run x (4*a) (-↑(d+west (4*a):Nat)-1) := by
  unfold Kite.bit west
  rw [relative,relative]
  constructor <;> congr 1 <;> omega

theorem crossed (u : Nat) :
    (d≤u ∧ d+west u≤u-d) ↔ ∃v≤u,meeting d v := by
  simp only [contact]
  unfold west
  constructor
  · exact fun _ => ⟨4*d,by omega,rfl⟩
  rintro ⟨v,l,rfl⟩;omega

def send (u z : Nat) : Option PairBits :=
  if (d≤u ∧ d+west u≤u-d) ∧ u%4=0 ∧ z=d+west u then some (packet (localRow x d) (u/4)) else none

def relay : Nat → Nat → Option PairBits
  | 0,z => send x d 0 z
  | u+1,z => (send x d (u+1) z).or (relay u (z+1))

def flight (u z : Nat) (y : PairBits) :=
  ∃a k,d≤a ∧ u=4*a+k ∧ d+2*a=z+k ∧ packet (localRow x d) a=y

theorem sent (u z : Nat) (y : PairBits) :
    send x d u z=some y ↔
    ∃a,d≤a ∧ u=4*a ∧ z=d+2*a ∧ packet (localRow x d) a=y := by
  rw [send]
  constructor
  · split
    · next g =>
      obtain ⟨⟨l,h⟩,e,r⟩ := g
      unfold west at h r
      exact fun j => ⟨u/4,by omega,by omega,by omega,Option.some.inj j⟩
    intro j;contradiction
  rintro ⟨a,l,rfl,rfl,rfl⟩
  rw [if_pos ⟨by unfold west;omega,by omega,by unfold west;omega⟩,
    show 4*a/4=a by omega]

theorem aloneInFlight (u z : Nat) (y b : PairBits)
    (g : flight x d u z y) (h : flight x d u z b) : y=b := by
  obtain ⟨a,k,_,l,m,rfl⟩ := g
  obtain ⟨v,c,_,f,q,rfl⟩ := h
  rw [show a=v by omega]

theorem moves (u z : Nat) (y : PairBits) :
    relay x d u z=some y ↔ flight x d u z y := by
  induction u generalizing z with
  | zero =>
    rw [relay,sent]
    constructor
    · rintro ⟨a,g,l,m,rfl⟩
      exact ⟨a,0,g,l,m.symm,rfl⟩
    rintro ⟨a,k,g,l,m,rfl⟩
    exact ⟨a,g,by omega,by omega,rfl⟩
  | succ u ih =>
    rw [relay]
    cases h : send x d (u+1) z with
    | some b =>
      obtain ⟨a,g,l,m,rfl⟩ := (sent ..).mp h
      have q : flight x d (u+1) z (packet (localRow x d) a) := ⟨a,0,g,l,m.symm,rfl⟩
      exact ⟨fun r => (Option.some.inj r) ▸ q,fun e => congrArg some (aloneInFlight _ _ _ _ _ _ q e)⟩
    | none =>
      change relay x d u (z+1)=some y ↔ _
      rw [ih]
      constructor
      · rintro ⟨a,k,g,l,m,rfl⟩
        exact ⟨a,k+1,g,by omega,by omega,rfl⟩
      rintro ⟨a,k,g,l,m,rfl⟩
      cases k with
      | zero =>
        have q := (sent x d (u+1) z _).mpr ⟨a,g,l,m.symm,rfl⟩
        rw [h] at q;contradiction
      | succ k => exact ⟨a,k,g,by omega,by omega,rfl⟩

theorem received (u : Nat) (y : PairBits) :
    relay x d u 0=some y ↔ ∃a,d≤a ∧ u=d+6*a ∧ packet (localRow x d) a=y := by
  rw [moves]
  constructor
  · rintro ⟨a,k,g,l,m,rfl⟩;exact ⟨a,g,by omega,rfl⟩
  rintro ⟨a,g,rfl,rfl⟩
  exact ⟨a,d+2*a,g,by omega,by omega,rfl⟩

theorem receipt (a : Nat) (g : d≤a) :
    relay x d (d+6*a) 0=some (packet (localRow x d) a) :=
  (received ..).mpr ⟨a,g,rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Orbit
