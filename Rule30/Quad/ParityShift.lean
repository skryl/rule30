import Rule30.Quad.ParityMachine

/-!
The two clocks are joined by explicit maps. Going from the site 15
clock to the site 2 clock preserves parity on all inputs and takes
eighteen physical ticks. The reverse path on odd inputs takes 254
ticks. This gives reductions between the two even-word questions.
-/
namespace Rule30.Quad.Parity
open Compact (Suffix processor alarm)
open Packet (Has evolve)
open Plan.Packed (join)
open Center.Masks (zeroes zeroes_bit)
open Center.Cycle (Member)
open Center.Reverse (short)

def forward (a : Nat) := evolve (join 1 31 (Tap.block >>> 241) a) 18
def back (a : Nat) := evolve (join 1 241 (block >>> 31) a) 254

private def listen := Motion.words 18 0x3e017 0x1f00

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem check_low (b : Bool) :
    Tap.group b &&& Motion.scan 15 (zeroes 15 0) listen=Tap.group b :=
  by decide +revert +kernel

theorem switch {x : Row} (h : Tap.Window x) : Window (run x 18) := by
  have p : Motion.Left x 0 (Motion.code wire listen) := h.left
  have m := p.execute (by decide : 0<15) (Motion.restrict (Tap.member h) (check_low _))
  have z : Member (run x 18) 0 15 (zeroes 15 0) := m.2
  have e : (Center.Reverse.word (run x 18) (0+1) 15).testBit 0=run x 18 1 := by
    simpa using Center.word_bit (run x 18) (0+1) (show 0<15 by decide)
  rw [Member,zeroes_bit (by decide) (short _ _ _),e] at z
  exact ⟨m.1,by simpa using z⟩

theorem switch_back {x : Row} (w : Window x) (one : x 2=true) :
    Tap.Window (run x 254) := by
  have r := w.ready
  rw [one] at r
  rw [show 254=238+16 by rfl,run_add]
  exact Tap.expose r

theorem launch (a : Nat) : run (Tap.seed a) 18=seed (forward a) := by
  have h := Tap.prepared a
  have p : Has (Tap.seed a) (-16) 31 (Tap.block >>> 241) := by
    intro i hi
    rw [Nat.testBit_shiftRight,h.block_bits _ (by omega)]
    congr 1
    omega
  exact unique (switch h) ((Suffix.prepend (j:=(-16)) (n:=31) (Tap.word a) p).after 18)

theorem land (a : Nat) (go : ¬Tap.done a) :
    run (seed a) 254=Tap.seed (back a) := by
  have h := prepared a
  have one : seed a 2=true := by
    rw [cell];cases z : a.testBit 0
    · exact (go z).elim
    rfl
  have p : Has (seed a) (-239) 241 (block >>> 31) := by
    intro i hi
    rw [Nat.testBit_shiftRight,h.block_bits _ (by omega)]
    congr 1
    omega
  exact Tap.unique (switch_back h one) ((Suffix.prepend (j:=(-239)) (n:=241)
    (word a) p).after 254)

theorem preserve (a : Nat) : (forward a).testBit 0=a.testBit 0 := by
  have h := (Tap.prepared a).read.2
  rw [show 19=18+1 by rfl,run_add,launch,(prepared _).read.2,cell,Tap.cell] at h
  simpa using h

theorem preserves (a : Nat) : Tap.done (forward a) ↔ Tap.done a := by
  rw [Tap.done,Tap.done,preserve]

theorem feed (a : Nat) (go : ¬Tap.done a) : forward (back a)=next a := by
  have e := step a
  rw [show 272=254+18 by rfl,run_add,land a go,launch] at e
  apply Nat.eq_of_testBit_eq
  intro i
  rw [word,word,e]

theorem return_word (a : Nat) (go : ¬Tap.done a) : back (forward a)=Tap.next a := by
  have e := Tap.step a go
  rw [show 272=18+254 by rfl,run_add,launch,land _ (fun h => go ((preserves a).mp h))] at e
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Tap.word,Tap.word,e]

theorem commute (a : Nat) (go : ¬Tap.done a) :
    next (forward a)=forward (Tap.next a) := by
  rw [←feed (forward a) (fun h => go ((preserves a).mp h)),return_word a go]

theorem reduction (a : Nat) :
    Halts Tap.next Tap.done a ↔ Halts next Tap.done (forward a) := by
  rw [Tap.correct,correct,←launch]
  constructor
  · rintro ⟨t,e⟩
    by_cases lo : t<18
    · have := ((Tap.prepared a).detector t (by omega)).mp e
      omega
    exact ⟨t-18,by rw [←run_add,Nat.add_sub_of_le (by omega)];exact e⟩
  rintro ⟨t,e⟩
  exact ⟨18+t,by rw [run_add];exact e⟩

theorem converse (a : Nat) :
    Halts next Tap.done a ↔ Tap.done a ∨ Halts Tap.next Tap.done (back a) := by
  by_cases halt : Tap.done a
  · exact iff_of_true ⟨0,halt⟩ (Or.inl halt)
  rw [or_iff_right halt,correct,Tap.correct,←land a halt]
  constructor
  · rintro ⟨t,e⟩
    by_cases lo : t<254
    · have f := ((prepared a).detector t (by omega)).mp e
      exact (halt ((cell a).symm.trans f.2)).elim
    exact ⟨t-254,by rw [←run_add,Nat.add_sub_of_le (by omega)];exact e⟩
  rintro ⟨t,e⟩
  exact ⟨254+t,by rw [run_add];exact e⟩

end Rule30.Quad.Parity
