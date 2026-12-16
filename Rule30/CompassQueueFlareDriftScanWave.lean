import Rule30.CompassQueueFlareDriftScanSource

/-! Physical contacts every 571 or 573 ticks. At each contact site zero selects one parity of a fixed grid. The first low among its pins is the passing signal. No information east of the signal is used. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Duet (Word Cfg)

open Center (word_bit)
open Center.Reverse (word short)

def yes (k : Nat) := Mill.Socket.load bare k false true false
def date (k : Nat) := 50+572*k
def even (k : Nat) := decide (k%2=0)
def tickAt (m j : Nat) := 49+572*j+if even (m+j) then 1 else 0
def pin (q : Nat) : Int := (if even q then 2 else 3)+286*↑q
def lit (x : Row) (q : Nat) := (x 0 == even q) && !(x (pin q))

theorem signal (k : Nat) : Hit (trace (yes k) 2) (date k) := by
  have h := (Mill.Socket.ready k).opened.alarm (z:=false) (a:=true) (b:=false) (c:=false) rfl
  rw [Mill.Socket.direct] at h
  exact h

theorem travels (k j : Nat) :
    Wave (run (yes k) (33+j)) (site (22*k)) j := by
  have h := (Mill.Socket.ready k).opened.flight (z:=false) (a:=true) (b:=false) (c:=false) rfl j
  rw [Mill.Socket.change,if_neg (by decide),←run_add,←Nat.add_assoc] at h
  exact h

theorem portrait {m i j : Nat} (h : j≤span m i) :
    let q := span m i-j
    let z := if even q then 17 else 16
    let x := run (yes (span m i)) (tickAt m j)
    Band x (1+286*↑q) (phase z) 5 (flight z) := by
  dsimp only
  have e : even (m+j)=even (span m i-j) := by
    simp only [even,decide_eq_decide,span] at *
    omega
  let z := if even (span m i-j) then 17 else 16
  have g : z=17 ∨ z=16 := by unfold z;split <;> simp
  have u : (572*j+z)%26=z := by omega
  rw [show tickAt m j=33+(572*j+z) by rw [tickAt,e];unfold z;split <;> omega]
  have v := travels (span m i) (572*j+z)
  rw [Wave,u,show center (site (22*span m i)) (572*j+z)=1+286*↑(span m i-j:Nat)
    by unfold center site;omega] at v
  exact v.phase ((modulo _).trans (by rw [u]))

theorem pins {q : Nat} {x : Row}
    (h : Band x (1+286*↑q) (phase (if even q then 17 else 16)) 5
      (flight (if even q then 17 else 16))) :
    x 0=even q ∧ x (pin q)=false ∧ ∀ r<q,even r=even q → x (pin r)=true := by
  constructor
  · rw [h.1 _ (by omega)]
    cases e : even q
    · rw [if_neg (by decide),same (j:=phase 16-1) (by omega)];decide
    rw [if_pos rfl,same (j:=phase 17-1) (by omega)];decide
  constructor
  · have p := h.2
    let n : Fin 32 := ⟨word x (1+286*↑q) 5,short ..⟩
    cases e : even q
    · have u : ∀ i : Fin 32,(flight 16).testBit i.val=true → i.val.testBit 2=false :=
        by decide +kernel
      rw [e,if_neg (by decide)] at p
      have v := u n p
      unfold n at v;dsimp only at v
      rw [word_bit _ _ (show 2<5 by decide)] at v
      rw [pin,e,if_neg (by decide),←v]
      congr 1;omega
    have u : ∀ i : Fin 32,(flight 17).testBit i.val=true → i.val.testBit 1=false :=
      by decide +kernel
    rw [e,if_pos rfl] at p
    have v := u n p
    unfold n at v;dsimp only at v
    rw [word_bit _ _ (show 1<5 by decide)] at v
    rw [pin,e,if_pos rfl,←v]
    congr 1;omega
  intro r l a
  rw [pin,a]
  rw [h.1 _ (by split <;> omega)]
  cases e : even q
  · rw [if_neg (by decide),if_neg (by decide),same (j:=phase 16+2) (by omega)];decide
  rw [if_pos rfl,if_pos rfl,same (j:=phase 17+1) (by omega)];decide

theorem bland (m j : Nat) :
    let x := run bare (tickAt m j)
    x 0=even (m+j) ∧ ∀ q,even q=even (m+j) → x (pin q)=true := by
  dsimp only
  constructor
  · rw [Mill.Socket.orbit,tickAt]
    cases e : even (m+j)
    · rw [if_neg (by decide),same (j:=38+39*49) (by omega)];decide
    rw [if_pos rfl,same (j:=38+39*50) (by omega)];decide
  intro q h
  rw [Mill.Socket.orbit,pin,h,tickAt]
  cases e : even (m+j)
  · rw [if_neg (by decide),if_neg (by decide),same (j:=41+39*49) (by omega)];decide
  rw [if_pos rfl,if_pos rfl,same (j:=40+39*50) (by omega)];decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan
