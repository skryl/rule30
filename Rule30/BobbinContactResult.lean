import Rule30.BobbinContactBridge

/-! Five literal startup sites. An autonomous NAND at a generated high, its returned head and its detector. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Contact
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (alarm reports pin)
open Echo (front)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {a b c d : Bool} {w : Word} {i j k m n p s t : Nat}

theorem machine (n : Nat) (a b : Bool) :
    let z := (encoding n).row [a,b]
    let c := CTS.initial source (Pin.input a b)
    (simulation n).Rel c z ∧
    (alarm.eventually z ↔ Halts CTS.next CTS.halted c) ∧
    (alarm.eventually z ↔ (a && b)=false) ∧
    ((a && b)=false → (∀ j,line source (Pin.input a b) j=[] ↔ Pin.stop a b≤j) ∧
      parse n a b (Pin.stop a b) (now n a b (Pin.stop a b)) (Pin.stop a b) [] ∧
      Pin.time a b (Pin.stop a b)<arrival n ∧ reports (run z) (arrival n)) ∧
    ((a && b)=true → (∀ t,¬alarm.fires (run z t)) ∧ Pops.Growing (Pin.input a b)) := by
  dsimp only
  refine ⟨begins n a b,?_⟩
  rw [installed]
  obtain ⟨u,v,w⟩ := decision n a b
  refine ⟨u.trans (Pin.exact a b).symm,u,?_,?_⟩
  · intro h
    have l := (Pin.ending h).1
    exact ⟨Pin.exhaustion h,(unique n _ _ l _ _).mpr
      ⟨rfl,((Pin.exhaustion h _).mpr (Nat.le_refl _)).symm⟩,within _ l h,v h⟩
  intro h
  refine ⟨w h,?_⟩
  rw [Bool.and_eq_true] at h
  obtain ⟨rfl,rfl⟩ := h
  exact Pin.grows

theorem witness (n : Nat) (a b : Bool) :
    let z := run ((encoding n).row [a,b])
    z write (bit n write)=(!(a && b)) ∧
    z read (bit n read)=z write (bit n write) ∧
    z (arrival n) 0=(!z read (bit n read)) ∧
    (reports z (arrival n) ↔ z read (bit n read)=true) ∧
    (alarm.eventually ((encoding n).row [a,b]) ↔ z read (bit n read)=true) := by
  rw [installed]
  have h := (decision n a b)
  have q : reports (real n a b) (arrival n) ↔ (a && b)=false :=
    ⟨fun z => h.1.mp ⟨_,z.1⟩,h.2.1⟩
  change real n a b write _=_ ∧ real n a b read _=real n a b write _ ∧
    real n a b (arrival n) 0=(!real n a b read _) ∧
    (reports (real n a b) _ ↔ real n a b read _=true) ∧
    (alarm.eventually _ ↔ real n a b read _=true)
  obtain ⟨w,v⟩ := pair n a b
  rw [q,h.1,w,v,(arrived n a b).1]
  cases a <;> cases b <;> decide

theorem causal (n : Nat) (h : s≤read) :
    (∀ t,¬alarm.fires (real n true true t)) ∧
    (∀ i w,¬parse n true true 14 (trial n s read) i (true::w)) ∧
    trial n s read (bit n read)=true ∧ reports (trial n s) (arrival n) := by
  have a := front n s
  have z (t : Nat) (l : s≤t) :
      trial n s t (bit n t)=(!real n true true t (bit n t)) := by
    rw [trial,transport a l,flip,CyclicScan.Duet.change.bit]
    simp
  have u : read<arrival n := by
    have := (timing n).2.2.2
    unfold arrival
    omega
  have e := z (arrival n) (by omega)
  rw [show bit n (arrival n)=0 by unfold bit;omega,(arrived _ _ _).1] at e
  have f := z read h
  rw [(pair _ _ _).2] at f
  refine ⟨quiet _,erased _ h,f,?_,?_⟩
  · rw [Crossing.fires,e,trial,unchanged a _ _ (by unfold bit;omega),
      unchanged a _ _ (by unfold bit;omega),(arrived _ _ _).2.1,(arrived _ _ _).2.2]
    decide
  intro t l
  rw [trial,Crossing.fires,unchanged a _ _ (by unfold bit;omega),
    unchanged a _ _ (by unfold bit;omega),unchanged a _ _ (by unfold bit;omega),←Crossing.fires]
  exact quiet _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Contact
