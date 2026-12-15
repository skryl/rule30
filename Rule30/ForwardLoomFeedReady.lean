import Rule30.ForwardLoomSwitchBlock

/-! A clean launch is tested on its physical orbit only. The
unmodified Relay supplies both launch alternatives. -/
namespace Rule30.ForwardLoom.Feed
open Rotor.Front.Pair.Compass.Queue.Flare
open Toggle (atSite)
open Switch (State Packet)
open Relay (depth)
open Center.Reverse (word short)

def Ready (x : Row) (d : Nat) (b : State) :=
  (∀ s<d, Toggle.Clear (run x s) (d-s)) ∧ Packet (run x d) 0 b

def state (b : Bool) : State := if b then .first else .third
def delay (m : Nat) := Toggle.due (depth m) 0

theorem quiet {x : Row} (p : ∀ i≤(17:Int), x i=Toggle.plain 0 i) :
    Packet x 0 .third := by
  constructor
  · intro i hi
    rw [p i (by dsimp [atSite,site] at hi;omega),Toggle.plain]
    apply same
    dsimp [atSite,site]
    omega
  have a : word x (atSite 0) 10=429 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases c : i<10
    · rw [Center.word_bit _ _ c,p _ (by dsimp [atSite,site];omega)]
      have t : ∀ j : Fin 10, Toggle.plain 0 (atSite 0+↑j.val)=(429:Nat).testBit j.val := by decide
      exact t ⟨i,c⟩
    have q := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 10≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) q),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 429<2^10) q)]
  rw [a]
  decide +kernel

theorem missed {x : Row} {n d t : Nat} (a : Armed x (site n)) (e : 0<n)
    (p : Toggle.aligned n (t+d)) (z : ∀ j<t+d+35, ¬lit (run x j)) :
    Ready (run x t) d .third := by
  constructor
  · intro s hs
    rw [←run_add,show d-s=t+d-(t+s) by omega]
    exact Toggle.field a p (fun j hj => z j (by omega)) _ (by omega)
  apply quiet
  intro i hi
  rw [←run_add,Toggle.track a _ _ (by dsimp [site];omega)
    (fun j hj => z j (by omega)),Toggle.plain]
  apply same
  dsimp [Toggle.aligned] at p
  omega

theorem relay (m : Nat) (b : Bool) : Ready (Memory.raw m b) (delay m) (state b) := by
  have p : Toggle.aligned 22 (delay m) := Toggle.synchronized m 0 0
  constructor
  · apply Toggle.field (Memory.top m b) p
    intro j hj
    exact Memory.noReport _ _ _ (.inr (by have := Memory.total m;dsimp [delay,Toggle.due] at *;omega))
  cases b
  · exact (missed (t:=0) (d:=delay m) (Memory.top m false) (by omega)
      (by rw [Nat.zero_add];exact p) (fun j _ => Memory.noReport m false _ (.inl rfl))).2
  have h := Toggle.arrival m 0
  rw [show Toggle.east (Memory.raw m true) 0=Memory.raw m true by funext i;simp [Toggle.east],
    show Toggle.mark 0=false by decide] at h
  exact h

def promotion (m : Nat) := depth m+12
def tap (m : Nat) := site (8*depth m)+39

private def ref := 0x370093e9f4fc78

theorem lost (m : Nat) :
    Ready (Copy.flip (run (Memory.raw m true) (promotion m)) (tap m))
      (delay m-promotion m) .third := by
  rw [promotion,tap,run_add,Memory.raw,Relay.arrivalRow]
  change Ready (Relay.edited (8*depth m) m) _ .third
  rw [Relay.predecessor]
  apply missed (Rounds.armed (8*depth m) (y:=ref) (by decide)) (by dsimp [depth];omega)
  · dsimp [Toggle.aligned,delay,Toggle.due]
    omega
  intro j hj
  cases j with
  | zero =>
    exact (Rounds.armed (8*depth m) (y:=ref) (by decide)).1.quiet
      (by dsimp [site];omega) (by dsimp [site,depth];omega)
  | succ j =>
    rw [Nat.add_comm,run_add,show run (Rounds.install (8*depth m) ref) 1=Relay.edited (8*depth m) m
      from (Relay.predecessor _ _).symm]
    exact (Relay.difference _ _).2.2 _ (by dsimp [delay,Toggle.due] at hj;omega)

end Rule30.ForwardLoom.Feed
