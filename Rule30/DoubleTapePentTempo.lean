import Rule30.DoubleTapePentFlashShort

/-!
Two emissions of different costs are displaced by a multiple of six
sites. Stock alignment fixes the displacement uniquely for each early
time. Check just one mismatched bit in each overlapping pair. If the
initial packet does not suffice, project the first lane forward.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Tempo
open Ruler Routing.Op Watch Flash Receiver.Wave.Dispatch
set_option Elab.async false
set_option exponentiation.threshold 1024

def Clash (x y : Row) (t : Nat) (d : Int) :=
  ∀ j≥(-900:Int),run x t (j+d)=y j

variable {x y : Row} {q r : State} {t : Nat} {d j : Int}

private theorem signature (u : Fin 101) :
    (∀ i : Fin 12,bit (95+(-850+i.val)+u.val)=bit (95+(-850+i.val))) → u.val=0 :=
  by decide +revert +kernel

theorem bounds (q : State) : wait q≤158 ∧ 582≤place q ∧ 7242≤10*place q+9*wait q :=
  by decide +revert +kernel

private theorem lower (a : Burst x q) (t : Nat) (hi : j≤ -220) :
    run x t j=stock t (j-↑t) := by
  obtain ⟨b,_,g⟩ := bounds q
  by_cases l : wait q≤t
  · exact clipped a l (by omega)
  have z : run x t j=run (stock 0) t j := light_cone (fun _ _ _ => a.west _ (by omega))
  have u := phase 0 t
  rw [Nat.zero_add] at u
  rw [z,←u,frame,Int.sub_add_cancel]

theorem align (a : Burst x q) (b : Burst y r) (c : Clash x y t d)
    (hi : d≤240) : (10*(t:Int)+d)%101=0 := by
  let u : Fin 101 := ⟨((10*(t:Int)+d)%101).toNat,by omega⟩
  have z : u.val=0 := by
    apply signature
    intro i
    have s := c (-850+i.val) (by omega)
    rw [lower a _ (by omega),b.west _ (by omega),stock,stock] at s
    simp only [Int.natCast_zero,Int.mul_zero,Int.add_zero] at s
    rw [←s]
    apply bit.same
    dsimp [u]
    omega
  dsimp [u] at z
  omega

private def offset (t : Nat) : Int := 6*((-170*(t:Int)+50)%101-50)

private theorem offset_eq (s : (10*(t:Int)+d)%101=0)
    (lo : -240≤d) (hi : d≤240) (e : d%6=0) : d=offset t := by
  have a : (d/6+170*t)%101=0 := by omega
  have b : -170*(t:Int)+50=101*(-((d/6+170*t)/101))+(d/6+50) := by omega
  unfold offset
  rw [b,Int.add_emod,Int.mul_emod_right,Int.zero_add,
    Int.emod_emod,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private def stockPrefix := 109681815625276754903341147982090077897518030202549285471255604034369371993902183288527193767325410433441236588874588950039134
private def band := stockPrefix ||| (110 <<< 419)
private def start (q : State) := band ||| (expanded q <<< 426)

private theorem front (h : Strong x q) : Fits x (-480) 426 band := by
  have e : Fits x (-480) 419 stockPrefix := by
    intro i hi
    rw [h.west _ (by omega)]
    exact (show ∀ k : Fin 419,stock 0 (-480+k.val)=stockPrefix.testBit k.val by
      decide +kernel) ⟨i,hi⟩
  exact e.join h.seam (by decide)

private theorem ready (h : Strong x q) : Fits x (-480) (426+length q) (start q) :=
  (front h).join h.packet (by decide)

private def site (q : State) : Nat → Int
  | 7 => -128
  | 10 => -99
  | 13 => -95
  | 16 => -65
  | 19 => -63
  | 29 => -120
  | 32 => -97
  | 35 => -74
  | 38 => if q=1 then -59 else if q=4 then -56 else -55
  | 51 => -115
  | 54 => -84
  | 57 => if q=1 then -64 else if q=4 then -69 else -55
  | 60 => -56
  | 73 => -102
  | 76 => -73
  | 98 => -65
  | 120 => -63
  | _ => -57

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem checked (q : State) (v : Fin 158) :
    let t := v.val
    let d := offset t
    let j := site q t
    let i := (480+j+d-t).toNat
    t<wait q → -240≤d → d≤240 → d≠0 →
    -61≤ -810+(place q:Int)+3+t-d+2*(wait q-t:Nat) →
      -480≤j ∧ j< -54 ∧ -480+(i:Int)+t=j+d ∧
      i<Quick.clear (start q) (426+length q) t ∧
      (evolve (start q) t).testBit i≠band.testBit (480+j).toNat := by
  decide +revert +kernel

theorem early (a : Strong x q) (b : Strong y r) (c : Clash x y t d)
    (lo : -240≤d) (hi : d≤240) (e : d%6=0) (ne : d≠0)
    (s : (10*(t:Int)+d)%101=0) (l : t<wait q)
    (h : -61≤ -810+(place q:Int)+3+t-d+2*(wait q-t:Nat)) : False := by
  have g := checked q ⟨t,by have := bounds q;omega⟩
  dsimp only at g
  rw [←offset_eq s lo hi e] at g
  obtain ⟨l1,l2,w,f,z⟩ := g l lo hi ne h
  have v := Quick.reveal (ready a) t _ f
  rw [frame,w,c _ (by omega)] at v
  have out := front b (480+site q t).toNat (by omega)
  rw [show (-480:Int)+↑(480+site q t).toNat=site q t by omega] at out
  exact z (v.symm.trans out)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Tempo
