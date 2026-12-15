import Rule30.HiddenTileOakCode

/-! A single literal vertical word with no start clock. Recognition
works for every possible filling of the gaps between certified waves. -/
namespace Rule30.HiddenTile.Oak
open Ash (period probe sample)
open Rotor.Front.Pair.Compass (stock)
set_option maxRecDepth 4096

def anchor (k : Nat) := period*k+12967
def part (t : Nat) := wave true (45+t)
def found (r : Nat → Row) (t : Nat) : Prop :=
  ∀i<31291,r (t+i) station=part i

private theorem again (b : Bool) (u v : Nat) (a : 53≤u) (c : 53≤v)
    (d : u%101=v%101) : wave b u=wave b v := by
  rw [wave,if_neg (by omega),wave,if_neg (by omega),stock,stock]
  apply Rotor.Front.Pair.Compass.bit.same
  omega

private theorem foldWave (b : Bool) (u : Nat) :
    ∃v : Fin 154, (v.val=45 → u=45) ∧ (45≤u → 45≤v.val) ∧
      ∀i,wave b (u+i)=wave b (v.val+i) := by
  by_cases h : u<53
  · exact ⟨⟨u,by omega⟩,fun e => e,fun e => e,fun _ => rfl⟩
  let v : Fin 154 := ⟨53+(u-53)%101,by omega⟩
  have a : v.val=53+(u-53)%101 := rfl
  exact ⟨v,by omega,by omega,fun i => again _ _ _ (by omega) (by omega) (by omega)⟩


set_option maxHeartbeats 4000000
private theorem here : ∀b,∀v : Fin 154,
    (∀i : Fin 8,wave b (v.val+i.val)=part i.val) → b=true ∧ v.val=45 := by
  decide +kernel

private theorem header : ∀b,∀i : Fin 7,wave b i.val=wave true i.val := by
  decide +kernel

private theorem inside : ∀v : Fin 154,45≤v.val →
    (∀i : Fin 7,wave true (v.val+i.val)=wave true i.val) → False := by
  decide +kernel

private theorem edge : ∀d : Fin 6,
    (∀i : Fin 6,i.val+d.val<6 → part (31285+d.val+i.val)=wave true i.val) → False := by
  decide +kernel

theorem anchored {b u} (h : ∀i<8,wave b (u+i)=part i) :
    b=true ∧ u=45 := by
  obtain ⟨v,f,_,q⟩ := foldWave b u
  obtain ⟨e,g⟩ := here b v (fun i => (q i.val).symm.trans (h _ i.isLt))
  exact ⟨e,f g⟩


variable {t k : Nat} {r : Nat → Row} {b : Nat → Bool}

def interval (r : Nat → Row) (k : Nat) (v : Bool) :=
  ∀i,i≤121714 → r (anchor k+i) station=wave v i

theorem noAnchor {w : Bool} (a : interval r k w) (f : found r t)
    (l : t≤anchor k) (p : anchor k≤t+31290) : False := by
  let d := anchor k-t
  have e : t+d=anchor k := by unfold d;omega
  have h (i : Nat) (hi : i<7) (u : d+i<31291) : part (d+i)=wave true i := by
    rw [←f _ u,←Nat.add_assoc,e,a _ (by omega)]
    exact header _ ⟨i,hi⟩
  by_cases s : d≤31284
  · obtain ⟨v,_,g,q⟩ := foldWave true (45+d)
    apply inside v (g (by omega))
    intro i
    rw [←q,Nat.add_assoc]
    exact h _ i.isLt (by omega)
  refine edge ⟨d-31285,by omega⟩ ?_
  intro i hi
  dsimp only at hi ⊢
  rw [show 31285+(d-31285)=d by omega]
  exact h _ (by omega) (by omega)


private theorem zeros : ∀i : Fin 7,part i.val=false := by decide +kernel
private theorem lastHigh : ∀b,wave b 121713=true := by decide +kernel

theorem since {v : Bool} (a : interval r k v) (f : found r t)
    (l : anchor k≤t) (u : t≤anchor k+121713) : t=anchor k+45 ∧ v=true := by
  have bound : t≤anchor k+121707 := by
    apply Classical.byContradiction
    intro tooLate
    let i := anchor k+121713-t
    have hi : i<7 := by unfold i;omega
    have q := f i (by omega)
    rw [show t+i=anchor k+121713 by unfold i;omega,
      a _ (by decide),lastHigh,show part i=false from zeros ⟨i,hi⟩] at q
    contradiction
  have p (i : Nat) (h : i<8) : wave v (t-anchor k+i)=part i := by
    rw [←a _ (by omega),←Nat.add_assoc,show anchor k+(t-anchor k)=t by omega]
    exact f _ (by omega)
  obtain ⟨g,m⟩ := anchored p
  exact ⟨by omega,g⟩


theorem beforeNext {v w : Bool} (a : interval r k v) (z : interval r (k+1) w)
    (f : found r t) (l : anchor k≤t) (h : t<anchor (k+1)) :
    t=anchor k+45 ∧ v=true := by
  apply since a f l
  apply Classical.byContradiction
  intro high
  exact noAnchor z f (by omega) (by unfold anchor period at *;omega)

theorem synced {w : Bool} (a : interval r 0 w) (f : found r t) :
    ∃k,anchor k≤t ∧ t<anchor (k+1) := by
  have h : 12967<t := by
    apply Classical.byContradiction
    intro h
    exact noAnchor a f (by unfold anchor;omega) (by unfold anchor;omega)
  refine ⟨(t-12967)/period,?_⟩
  unfold anchor period
  omega

theorem positive (a : interval r k true) : found r (anchor k+45) := by
  intro i hi
  rw [Nat.add_assoc]
  exact a _ (by omega)

theorem Signals.decode (a : Signals r b) :
    found r t ↔ ∃k,t=anchor k+45 ∧ b k=true := by
  have d (k : Nat) : interval r k (b k) := a k
  constructor
  · intro f
    obtain ⟨k,l,h⟩ := synced (d 0) f
    exact ⟨k,beforeNext (d k) (d (k+1)) f l h⟩
  rintro ⟨k,rfl,g⟩
  exact positive (g ▸ d k)

end Rule30.HiddenTile.Oak
