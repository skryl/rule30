import Rule30.CompassQueueFlareShield

/-! A low literal releases the return through a fixed seven-cell
guard. A high literal keeps the same lower half quiet forever.
No assumption is made on any site above the literal. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short)

def spark : Nat → Nat
  | 0 => 0x2020202
  | 1 => 0x44044004
  | 2 => 0x40440444
  | 3 => 0x88880888
  | 4 => 0x11110111
  | 5 => 0xa282a082
  | 6 => 0x40440444
  | 7 => 0x40404040
  | 8 => 0x4040404
  | 9 => 0x88800880
  | 10 => 0x40004
  | 11 => 0x40400040
  | 12 => 0x8080808
  | 13 => 0x4040400
  | 14 => 0x44000400
  | 15 => 0x8000808
  | 16 => 0x1100110
  | 17 => 0x22002000
  | 18 => 0x80000800
  | 19 => 0x40004
  | 20 => 0x40004000
  | 21 => 0x40004
  | 22 => 0x40400040
  | 23 => 0x4040404
  | 24 => 0x10101000
  | 25 => 0x1000
  | 26 => 0x8000
  | _ => 0

def draw : Nat → Nat
  | 0 => 0x0
  | 1 => 0x0
  | 2 => 0x0
  | 3 => 0x0
  | 4 => 0x0
  | 5 => 0x0
  | 6 => 0x1
  | 7 => 0x2
  | 8 => 0x2
  | 9 => 0x2
  | 10 => 0x3
  | 11 => 0x3
  | 12 => 0x3
  | 13 => 0x4
  | 14 => 0x4
  | 15 => 0x4
  | 16 => 0x4
  | 17 => 0x5
  | 18 => 0x6
  | 19 => 0x7
  | 20 => 0x8
  | 21 => 0x8
  | 22 => 0x8
  | 23 => 0x8
  | 24 => 0x9
  | 25 => 0xa
  | 26 => 0xb
  | _ => 0

def sendPhase (t : Nat) : Int := 23+39*↑t-↑(draw t)
def sendSite (n t : Nat) : Int := gate n+5-↑(draw t)
def slides (t : Nat) := decide (draw t<draw (t+1))

set_option maxHeartbeats 2000000 in
private theorem trace : ∀ j : Fin 26,
    let t := j.val
    (draw (t+1):Int)=↑(draw t)+back (slides t) ∧
    Valid (sendPhase t) (slides t) 5 (spark t) (spark (t+1)) := by
  decide +kernel

variable {x : Row} {n t : Nat}

theorem Socket.begin (h : Socket x n) (b : x (terminal n)=false) :
    Band x (gate n+5) 23 5 (spark 0) := by
  have z := h.read
  rw [b] at z
  have r (i : Nat) (g : i<8) : (cap false).testBit i=x (gate n+↑i) := by
    rw [←z,word_bit _ _ g]
  constructor
  · intro i hi
    by_cases a : i<gate n
    · rw [h.1 _ a]
      congr 1
      omega
    have f : ∀ i : Fin 5,(cap false).testBit i.val=bit (18+↑i.val) := by
      decide +kernel
    have g := r (i-gate n).toNat (by omega)
    rw [f ⟨_,by omega⟩,show gate n+↑(i-gate n).toNat=i by omega] at g
    rw [←g]
    congr 1
    dsimp
    omega
  have u : ∀ i : Fin 32,i.val.testBit 0=true → i.val.testBit 1=false →
      i.val.testBit 2=false → (spark 0).testBit i.val=true := by decide +kernel
  apply u ⟨word x (gate n+5) 5,short ..⟩
  · rw [word_bit _ _ (by decide),show gate n+5+↑(0:Nat)=gate n+↑(5:Nat) by omega,←r _ (by decide)]
    decide
  · rw [word_bit _ _ (by decide),show gate n+5+↑(1:Nat)=gate n+↑(6:Nat) by omega,←r _ (by decide)]
    decide
  rw [word_bit _ _ (by decide),show gate n+5+↑(2:Nat)=gate n+↑(7:Nat) by omega,←r _ (by decide)]
  decide

theorem Socket.path (h : Socket x n) (b : x (terminal n)=false) (g : t≤26) :
    Band (run x t) (sendSite n t) (sendPhase t) 5 (spark t) := by
  induction t with
  | zero =>
    rw [sendSite,show draw 0=0 by decide,Int.natCast_zero,Int.sub_zero]
    exact h.begin b
  | succ t ih =>
    have u := trace ⟨t,by omega⟩
    dsimp only at u
    have v := (ih (by omega)).next u.2
    have w := u.1
    rw [show sendSite n t-back (slides t)=sendSite n (t+1) by unfold sendSite;omega,
      show sendPhase t+39-back (slides t)=sendPhase (t+1) by unfold sendPhase;omega] at v
    exact v

private theorem extend (h : Band x (sendSite n 26) (sendPhase 26) 5 (spark 26)) :
    Wave x (site n) 18 := by
  unfold Wave
  have e : sendSite n 26=center (site n) 18 := by
    unfold sendSite center site gate
    rw [show draw 26=11 by decide]
    omega
  rw [←e]
  have q : ∀ i : Fin 32,(spark 26).testBit i.val=true →
      (flight (18%26)).testBit i.val=true := by decide +kernel
  exact ⟨h.1.phase (by decide),q ⟨word x (sendSite n 26) 5,short x _ 5⟩ h.2⟩

theorem Socket.front (h : Socket x n) (b : x (terminal n)=false) :
    Wave (run x 26) (site n) 18 := extend (h.path b (by decide))

theorem Socket.sent (h : Socket x n) (b : x (terminal n)=false) :
    first x (26*(n+1)) := by
  rw [show 26*(n+1)=26+(flightTime n-18) by unfold flightTime;omega]
  apply first.shift ((h.front b).signal (by unfold flightTime;omega))
  intro t ht
  have u := (h.path b (by omega : t≤26)).1
  have e : ∀ j : Fin 26,draw j.val≤9 ∨ j.val=25 := by decide +kernel
  have g := e ⟨t,ht⟩
  dsimp only at g
  rcases g with f|rfl
  · exact u.quiet (by unfold sendSite gate;omega) (by unfold sendSite sendPhase gate;omega)
  rw [sendSite,show draw 25=10 by decide] at u
  cases n with
  | zero => exact u.near (by decide)
  | succ n =>
    exact u.quiet (by unfold gate;omega)
      (by unfold sendPhase gate;rw [show draw 25=10 by decide];omega)

theorem Socket.exact (h : Socket x n) : rings x ↔ x (terminal n)=false := by
  constructor
  · intro r
    cases b : x (terminal n)
    · rfl
    exact False.elim (h.silent b r)
  exact fun b => (h.sent b).rings

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare
