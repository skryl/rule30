import Rule30.ForwardLoomB75HarborWatch
import Rule30.ForwardLoomB75HarborDrift

namespace Rule30.ForwardLoom.B75.Harbor
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Rule30.Ruler (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has agree evolve)
open Rule30.Plan.Packed (join)
open Rule30.TrackChime hiding span
open Rule30.TrackChime.Trio (State)
open Rule30.HiddenTile.Ivy.Bud (Stored)
set_option Elab.async false
set_option maxHeartbeats 2000000

/-! One fixed rolling test on x=−884, including the entire unpadded
flight. The dense 146,969-cell word already contains the guard.
The sparse variant adds 174 high tests to the ordinary 379. -/

open Beacon.Long (test count)
open Rule30.Rotor.Front.Pair.Compass (bit)

def alarm (x : Row) (t : Nat) := test count false x t ∧ sweep x t
def heard (c : Config) (x : Row) (t : Nat) :=
  ∃m,t=c.epoch+1048576*m+15679 ∧ c.reg x (m+1)=3

variable {c : Config} {x : Row} {t : Nat} {dense : Bool}

theorem high (i : Nat) (j : Nat) (a : j=0 ∨ j=64360 ∨ j=64361) :
    Beacon.word (8+1111*i+j)=true := by
  rw [Beacon.word,Fixed.tone,if_neg (by omega),Fixed.baseline,if_neg (by omega)]
  rw [bit.same (j:=-164+10*↑(2109+(8+j)-662:Nat)) (by omega)]
  rcases a with rfl|rfl|rfl <;> decide +kernel

theorem contains (g : test count true x t) : alarm x t := by
  refine ⟨fun j l _ => g _ l (Or.inl rfl),?_⟩
  intro i l
  have p (j : Nat) (u : j=0 ∨ j=64360 ∨ j=64361) :
      run x (t+8+1111*i+j) sensor=true := by
    rw [show t+8+1111*i+j=t+(8+1111*i+j) by omega,
      g _ (by unfold Beacon.Long.length count;omega) (Or.inl rfl),high i j u]
  exact ⟨p 0 (by decide),p 64360 (by decide),p 64361 (by decide)⟩

theorem quiet (g : c.Loaded x) (h : c.pads=0) (a : alarm x t) : c.epoch≤t := by
  have p : Sent x c.west 0 c.extra := by rw [←h];exact g
  have old := close p a.2
  rw [←h] at old
  have u := delivered (a:=c.lane) (y:=program c.policy c.origin
    (Diagonal.control c.policy c.origin 1)) (x:=x) (n:=c.pads) (k:=c.extra) g
  unfold program at u
  have d := Bridge.update _ u
  have f := Beacon.Long.complete _ u
  change Beacon.Long.Frame count (run x (time c.pads c.extra+655)) 541678
    (label c.lane (payload x c.extra)) at f
  have blank : Beacon.Blank (run x c.epoch) := by
    have z := Diagonal.blank (Config.loaded g 0)
    rw [Nat.mul_zero,run] at z
    exact z
  have e := Beat.silent Diagonal.tiny d (by
    rw [←run_add,←run_add,Diagonal.cost,Nat.add_assoc]
    exact blank) false
  by_cases l : t<time c.pads c.extra+655
  · exact False.elim (Beacon.Long.gap a.1 l (by unfold count;omega) f.blank)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  have v := a.1
  rw [Beacon.Long.shift] at v
  by_cases z : j<541678
  · have s := ((f.exact e.1 _ z).mp v).1
    have no (q : Lane) (b : Bool) : label q b≠5 := by decide +revert +kernel
    exact False.elim (no _ _ s)
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt z)
  rw [Beacon.Long.shift] at v
  have y : Sequence.size Diagonal.pad≤w := Nat.le_of_not_lt (fun l => e.2 w l v)
  rw [Diagonal.cost] at y
  unfold Config.epoch
  omega

theorem signal (g : c.Loaded x) (a : heard c x t) (dense : Bool) : test count dense x t := by
  obtain ⟨m,rfl,e⟩ := a
  rw [Nat.add_assoc,Config.sensor g]
  exact ⟨m,rfl,e⟩

theorem sparse (g : c.Loaded x) (h : c.pads=0) : alarm x t ↔ heard c x t := by
  constructor
  · intro a
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (quiet g h a)
    obtain ⟨m,rfl,e⟩ := (Config.sensor g _ _).mp a.1
    exact ⟨m,by omega,e⟩
  exact fun a => contains (signal g a true)

theorem complete (g : c.Loaded x) (h : c.pads=0) :
    test count true x t ↔ heard c x t :=
  ⟨fun a => (sparse g h).mp (contains a),fun a => signal g a true⟩

theorem exact (g : c.Loaded x) (h : c.pads=0) : (∃t,alarm x t) ↔ c.fired x := by
  constructor
  · rintro ⟨t,a⟩
    obtain ⟨m,_,e⟩ := (sparse g h).mp a
    exact ⟨m,e⟩
  rintro ⟨m,e⟩
  exact ⟨_,(sparse g h).mpr ⟨m,rfl,e⟩⟩

theorem forever (g : c.Loaded x) (h : c.pads=0) :
    (∀u,∃t,u≤t ∧ alarm x t) ↔ c.fired x := by
  constructor
  · intro a
    obtain ⟨t,_,f⟩ := a 0
    exact (exact g h).mp ⟨t,f⟩
  rintro ⟨m,e⟩ u
  refine ⟨c.epoch+1048576*(m+u)+15679,by omega,(sparse g h).mpr ?_⟩
  exact ⟨m+u,rfl,Config.holds e (by omega)⟩

end Rule30.ForwardLoom.B75.Harbor
