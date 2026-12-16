import Rule30.CompassBellApertureSevenSoundPortRivetFlow

/-! The pulse is the occurrence of any of three seven-bit words.
Site zero carries the output. The four-cell alarm 0010
reports the first lost high independently of the pulse reader. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet

abbrev Rim := Nat → Bool

def pulse (f : Rim) :=
  (!f 7 && f 6 && f 5 && !f 4 && !f 3 && !f 2 && f 1) ||
  (f 7 && f 6 && !f 5 && f 4 && !f 3 && !f 2 && f 1) ||
  (f 7 && f 6 && f 5 && f 4 && !f 3 && !f 2 && !f 1)

def rim (x : Row) : Rim := fun j=>x (-↑j)
def gate (x : Row) := pulse (rim x)
def tick (x : Row) := gate x && x 0
def missing (x : Row) := gate x && !x 0
def Regular (x : Row) (t : Nat) :=
  gate x=decide (t%13=12) ∧ tick x=decide (t%13=12) ∧ ¬Sound.alarmBit.fires x

def pattern (f : Rim) (t : Nat) :=
  pulse f=decide (t%13=12) ∧ (pulse f && f 0)=decide (t%13=12) ∧
    (f 3,f 2,f 1,f 0)≠(false,false,true,false) ∧
    (t=25 → (f 3,f 2,f 1)=(false,false,true))

instance (f : Rim) (t : Nat) : Decidable (pattern f t) := by unfold pattern;infer_instance

private def strip (a b c : Bool) : Feed :=
  fun i=>if i<26 then card a b i else card c false (i-26)

def line (p : Feed) (t : Nat) : Rim := fun j=>(side (wave p) j t).1

private theorem equal (p : Feed) {t : Nat} (h : t<26) {j : Nat} (l : j≤7) :
    line p t j=(side (strip (p 0).1 (p 0).2 (p 1).1) j t).1 := by
  unfold line
  apply congrArg Prod.fst
  apply mirror
  intro i _ u
  unfold strip
  split
  · rename_i g
    exact localCard p g
  next g =>
    rw [wave,show i/26=1 by omega,show i%26=i-26 by omega]
    simp only [card,decide_eq_false (by omega : i-26≠24),Bool.and_false]

private def valid (a b c : Bool) (t : Nat) :=
  pattern (fun j=>(side (strip a b c) j t).1) t

private instance (a b c : Bool) (t : Nat) : Decidable (valid a b c t) := by
  unfold valid;infer_instance

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem correct : ∀(a b c : Bool) (t : Fin 26), valid a b c t.val := by decide +kernel

theorem patternAt (p : Feed) {t : Nat} (h : t<26) : pattern (line p t) t := by
  have v := correct (p 0).1 (p 0).2 (p 1).1 ⟨t,h⟩
  unfold valid at v
  simp only [pattern,pulse,equal p h (by decide : 0≤7),equal p h (by decide : 1≤7),
    equal p h (by decide : 2≤7),equal p h (by decide : 3≤7),equal p h (by decide : 4≤7),
    equal p h (by decide : 5≤7),equal p h (by decide : 6≤7),equal p h (by decide : 7≤7)]
  exact v

variable {p : Feed} {x : Row} {t : Nat}

theorem Regular.intact (h : Regular x t) : missing x=false := by
  have a := h.1
  have b := h.2.1
  unfold missing
  cases g : gate x <;> cases v : x 0 <;> simp [tick,g,v] at a b ⊢
  exact b a

theorem regular (h : Aligned x (wave p) t) (l : t<26) : Regular x t := by
  have u := patternAt p l
  rw [show line p t=rim x from (funext h).symm] at u
  exact ⟨u.1,u.2.1,mt (Sound.alarmBit_iff _).mp u.2.2.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
