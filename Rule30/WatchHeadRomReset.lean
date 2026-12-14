import Rule30.WatchHeadRom

/-!
The entire upper circuit, at any program length, recurs every
thirty ticks on an unedited Rule 30 trajectory. Each individual
program tile returns twice as often.
-/
namespace Rule30.HeadRom
open Packet Ruler
open Quad.Glider (after)

theorem shift (j : Int) :
    localRule (pattern j) (pattern (j+1)) (pattern (j+2))=pattern (j+30) := by
  have g : ∀ i : Fin 450, localRule (pattern i.val) (pattern (↑i.val+1))
      (pattern (↑i.val+2))=pattern (↑i.val+30) := by decide +kernel
  let a := (j%450).toNat
  have p (r : Int) : pattern (j+r)=pattern (↑a+r) := by
    rw [pattern,pattern,show (j+r)%450=(↑a+r)%450 by unfold a;omega]
  have z := p 0
  rw [Int.add_zero,Int.add_zero] at z
  rw [z,p 1,p 2,p 30]
  exact g ⟨a,by unfold a;omega⟩

theorem rotate (d : Deck) (t : Nat) (j : Int) (a : lane d.length≤j) :
    frame (seed d) t j=pattern (j-lane d.length+30*↑t) := by
  induction t generalizing j with
  | zero =>
    rw [origin,seed,if_neg (by unfold lane at *;omega),if_neg (by unfold lane at *;omega),
      if_neg (by omega)]
    simp
  | succ t ih =>
    rw [HeadPilot.tick,ih _ a,ih _ (by omega),ih _ (by omega),
      show j+1-lane d.length+30*↑t=j-lane d.length+30*(t:Int)+1 by omega,
      show j+2-lane d.length+30*↑t=j-lane d.length+30*(t:Int)+2 by omega,
      shift,show j-lane d.length+30*↑t+30=j-lane d.length+30*↑(t+1:Nat) by omega]

theorem cardReset (d : Deck) (i : Nat) (h : i<d.length) :
    Has (frame (seed d) 15) (lane i) 402 (tile d i) := by
  have a := link d (i+1) h
  rw [show lane (i+1)=lane i+↑(402:Nat) by unfold lane;omega] at a
  exact (after ((card d i h).append a) 15 (m:=402) (by decide)).replace
    (Nat.le_refl _) (tileCheck _)

theorem bank (d : Deck) (j : Int) (lo : 479≤j) : frame (seed d) 15 j=seed d j := by
  by_cases z : j<lane d.length
  · let i := (j-479).toNat/402
    let k := ((j-479)%402).toNat
    have a : i<d.length := by unfold i;unfold lane at z;omega
    have b : k<402 := by unfold k;omega
    have f := (cardReset d i a k b).symm.trans (card d i a k b)
    rwa [show lane i+↑k=j by unfold lane i k;omega] at f
  rw [rotate _ _ _ (by omega),pattern,seed,if_neg (by omega),if_neg (by omega),if_neg z,
    pattern,show (j-lane d.length+30*↑(15:Nat))%450=(j-lane d.length)%450 by omega]

theorem reset (d : Deck) (j : Int) (lo : 0≤j) : frame (seed d) 30 j=seed d j := by
  by_cases z : 479≤j
  · rw [show 30=15+15 by decide,add,same (bank d) 15 _ z,bank d _ z]
  have a : Has (seed d) (0+↑(479:Nat)) 60 wall := link d 0 (Nat.zero_le _)
  have b := (after ((front d).append a) 30 (m:=479) (by decide)).replace
    (Nat.le_refl _) socketCheck
  have f := (b j.toNat (by omega)).symm.trans (front d j.toNat (by omega))
  rwa [show (0:Int)+↑j.toNat=j by omega] at f

theorem reduce {p : Nat} {x : Row} {a : Int} (h : 0<p)
    (r : ∀ j≥a,frame x p j=x j) (t : Nat) (j : Int) (lo : a≤j) :
    frame x t j=frame x (t%p) j := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases b : t<p
    · rw [Nat.mod_eq_of_lt b]
    have e : frame x t j=frame x (t-p) j := by
      rw [show t=p+(t-p) by omega,add,same r _ _ lo,show p+(t-p)-p=t-p by omega]
    have m := Nat.add_mod_left p (t-p)
    rw [show p+(t-p)=t by omega] at m
    rw [e,ih _ (by omega),m]

theorem advance (d : Deck) (s k : Nat) :
    frame (live d s) (32*k)=live d (s+k) := by
  rw [live,←add,live,show 32*s+1+32*k=32*(s+k)+1 by omega]

end Rule30.HeadRom
