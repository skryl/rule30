import Rule30.WatchHeadHidden

/-!
Only cell 51 needs to vary in the initial word. During ordinary
execution a zero is stored as the alternate pattern. Changing just
that cell of any stored zero also supplies a valid one.
-/
namespace Rule30.Watched.Control.Motion.Head.Hidden

open Vault Vault.Ray

def changed : Pattern := ⟨60,template ^^^ 2^50⟩

def Live (x : Nat) (b : Bool) := shape x b ∨ (b=true ∧ changed.has x)

def raw (v : Bool) (extra : Nat) := template+2^50*v.toNat+2^60*extra

def alter (x : Nat) := x ^^^ 2^50

theorem live (b : Bool) (z : Nat) : Live (raw b z) b := by
  cases b
  · left
    change (template+2^50*false.toNat+2^60*z)%2^60=template
    rw [Nat.add_mul_mod_self_left];decide
  right
  refine ⟨rfl,?_⟩
  change (template+2^50*true.toNat+2^60*z)%2^60=changed.bits
  rw [Nat.add_mul_mod_self_left];decide

theorem altered {x : Nat} (h : Live x false) : Live (alter x) true := by
  right
  refine ⟨rfl,?_⟩
  have g : shape x false := h.resolve_right (fun e => Bool.false_ne_true e.1)
  have e : x%2^60=template := g
  exact Fifteen.changed e 50

theorem known {x : Nat} {b : Bool} (h : Live x b) :
    x%2^50=word ∧ x.testBit 50=b ∧
    (∀ i<34,readout x i=readout template i) ∧ readout x 34=(b,b) := by
  rcases h with h|⟨rfl,h⟩
  · obtain ⟨a,c⟩ := stored h
    obtain ⟨d,e⟩ := face (s:=side b) h
    rw [e]
    exact ⟨a,c,d,by cases b <;> rfl⟩
  have e := history (Match.same h) (by decide +kernel :
    2≤widths changed.size changed.bits 34)
  have f : ∀ i : Fin 34, readout changed.bits i.val=readout template i.val := by decide +kernel
  refine ⟨?_,?_,fun i hi => (e i (by omega)).trans (f ⟨i,hi⟩),?_⟩
  · unfold Pattern.has at h
    rw [←Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow _ (by decide : 50≤changed.size)),h]
    decide
  · rw [Match.same h 50 (by decide)];decide
  rw [e 34 (by decide)];decide +kernel

theorem active {x : Nat} {b : Bool} (h : Live x b) : entry 34 false x=position b := by
  change position (extra 34 false ^^ extract false (readout x 34))=_
  rw [(known h).2.2.2]
  cases b <;> rfl

theorem cycle {x : Nat} {b : Bool} (h : Live x b) (f : Gate) :
    (block f).good x ∧ Live ((block f).update x) (f b) := by
  obtain ⟨a,g⟩ := process 34 (walk x 34) false [gate f]
  have e : Ray.input 34 false (walk x 34)=position b := active h
  rw [e,transformed] at g
  unfold block body
  obtain ⟨v,k⟩ := done (m:=unit 34 false [gate f])
    (Nat.le_of_lt (bounds f).1) (bounds f).2 (known h).2.2.1 a g
  exact ⟨v,Or.inl k⟩

def sensor : Drive Gate where
  meaning := id
  shape := Live
  cell := 50
  literal := raw
  act := block
  valid := live
  value h := (known h).2.1
  pos f := by rw [(performance f).2];omega
  ok h := cycle h

end Rule30.Watched.Control.Motion.Head.Hidden
