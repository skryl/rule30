import Rule30.Quad.ParityInput

/-!
After each silent visit the data arrived from site 15 at the next visit.
The prefix at that next visit carries three copies, one inverted. Editing
just the earlier site 15 reverses the report while leaving the controller
ready for further visits. No intervention occurs on the ordinary orbit.
-/
namespace Rule30.Quad.Parity
open Compact (alarm processor)
open Center.Masks (repeatBlock repeat_bit)
open Center.Cycle (Member)
open Center.Reverse (short)
open Station (Ready)

def rails (b : Bool) : Nat := if b then 14 else 20

def bus (x : Row) (b : Bool) :=
  x 2=b ∧ x 3=true ∧ x 4=b ∧ x 5=(!b)

private def railset (b : Bool) := repeatBlock 32 (2^(rails b)) 10
private def relayListen := Motion.words 18 0x3e017 0x1f00

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem relay_checked (b : Bool) :
    Tap.group b &&& Motion.scan 15 (railset b) relayListen=Tap.group b :=
  by decide +revert +kernel

theorem copy {x : Row} (h : Tap.Window x) : bus (run x 18) (x 15) := by
  have p : Motion.Left x 0 (Motion.code wire relayListen) := h.left
  have m := p.execute (by decide : 0<15) (Motion.restrict (Tap.member h) (relay_checked _))
  let y := run x 18
  let w := Center.Reverse.word y 1 15
  have z : Member y 0 15 (railset (x 15)) := m.2
  rw [Member,Int.zero_add,railset,repeat_bit,Bool.and_eq_true,
    Nat.testBit_two_pow,decide_eq_true_eq] at z
  have e : w % 2^5=rails (x 15) := (of_decide_eq_true z.2).symm
  have c (i : Nat) (hi : i<5) : y (1+↑i)=(rails (x 15)).testBit i := by
    rw [←e,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
    exact (Center.word_bit y 1 (show i<15 by omega)).symm
  have a : y 2=(rails (x 15)).testBit 1 := c 1 (by decide)
  have b : y 3=(rails (x 15)).testBit 2 := c 2 (by decide)
  have d : y 4=(rails (x 15)).testBit 3 := c 3 (by decide)
  have f : y 5=(rails (x 15)).testBit 4 := c 4 (by decide)
  change bus y (x 15)
  rw [bus,a,b,d,f]
  cases x 15 <;> decide

theorem forward_low (a : Nat) :
    (forward a).testBit 0=a.testBit 0 ∧ (forward a).testBit 1=true ∧
    (forward a).testBit 2=a.testBit 0 ∧ (forward a).testBit 3=(!a.testBit 0) := by
  have h := copy (Tap.prepared a)
  rw [launch,Tap.cell] at h
  rw [word,word,word,word]
  exact h

private theorem move (f : Nat → Nat) (a n : Nat) :
    iterateSource f a (n+1)=f (iterateSource f a n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact ih (f a)

theorem advance (a n : Nat) : value a (n+1)=next (value a n) := move _ _ _

def quiet (a n : Nat) := ¬alarm.fires (run (seed a) (date n))

theorem low {a n : Nat} (ok : quiet a n) : ¬Tap.done (value a n) :=
  fun e => ok ((check a n).mpr ((Tap.even _).mp e))

theorem transfer {a n : Nat} (ok : quiet a n) :
    let y := run (seed a) (n*272+254)
    Tap.Window y ∧ y 15=(value a (n+1)).testBit 0 ∧
    bus (run (seed a) ((n+1)*272)) (y 15) ∧
    (alarm.fires (run (seed a) (date (n+1))) ↔ y 15=false) := by
  dsimp
  have p := low ok
  have c := preserve (back (value a n))
  rw [feed _ p,←advance] at c
  rw [run_add,whole,land _ p,Tap.cell,check,c]
  have h := copy (Tap.prepared (back (value a n)))
  rw [launch,feed _ p,←advance,Tap.cell] at h
  rw [whole]
  exact ⟨Tap.prepared _,rfl,h,by rw [←c];exact (Tap.even _).symm⟩

theorem direct {a n : Nat} (ok : quiet a n) (v : Bool) :
    let y := Fresh.assign (run (seed a) (n*272+254)) 15 v
    bus (run y 18) v ∧
    run y 19 1=(!v) ∧
    (∀ i<21, run y (48+10*i) (-20+↑i)=v) ∧
    Ready (run y 256) processor v ∧
    (∀ t<272, alarm.fires (run y t) ↔ t=19 ∧ v=false) ∧
    Window (run y 290) := by
  let x := run (seed a) (n*272+254)
  let y := Fresh.assign x 15 v
  have h : Tap.Window x := (transfer ok).1
  have d : y 15=v := by simp [y,Fresh.assign]
  have g : Tap.Window y := h.replace (by intro i hi;unfold y;rw [Fresh.assign,if_neg (by omega)])
  obtain ⟨z,b,r,k⟩ := Tap.single h v
  have e : Window (run y 290) := by
    rw [show 290=256+34 by decide,run_add]
    exact expose r
  exact ⟨by rw [←d];exact copy g,z,b,r,k,e⟩

end Rule30.Quad.Parity
