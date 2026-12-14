import Rule30.RetainSweep

/-!
Two fixed clocks for each of the sixty-four possible right exteriors.
One eighty-tick read, one selective write and a long wait. The write
has exactly the address and the data of the next read in all eight
input cases. The phases are fixed for all visits to the register.
-/
namespace Rule30.Rotor.Retain
open Ruler Orbit

structure Slot where
  begin : Bool
  put : Nat
  duration : Nat
  deriving DecidableEq, Repr

def Slot.get (s : Slot) := phaseTime s.begin
def Slot.endTime (s : Slot) := s.put+s.duration

private structure Entry where
  g : Nat
  clock : Slot

private def table : List Entry := [
  ⟨57,⟨false,6637,26⟩⟩,
  ⟨4,⟨false,6777,26⟩⟩,
  ⟨52,⟨false,6781,26⟩⟩,
  ⟨7,⟨false,6853,20⟩⟩,
  ⟨26,⟨false,6864,26⟩⟩,
  ⟨24,⟨false,7186,20⟩⟩,
  ⟨40,⟨false,7216,20⟩⟩,
  ⟨59,⟨false,7365,20⟩⟩,
  ⟨43,⟨false,7426,26⟩⟩,
  ⟨41,⟨false,7494,26⟩⟩,
  ⟨55,⟨false,7559,20⟩⟩,
  ⟨23,⟨false,7586,26⟩⟩,
  ⟨8,⟨false,7797,26⟩⟩,
  ⟨6,⟨false,7885,26⟩⟩,
  ⟨53,⟨false,8015,26⟩⟩,
  ⟨20,⟨false,8178,20⟩⟩,
  ⟨21,⟨false,8972,20⟩⟩,
  ⟨54,⟨false,8993,20⟩⟩,
  ⟨10,⟨false,9051,26⟩⟩,
  ⟨9,⟨false,9169,20⟩⟩,
  ⟨27,⟨false,9374,26⟩⟩,
  ⟨25,⟨false,9812,26⟩⟩,
  ⟨56,⟨false,10211,26⟩⟩,
  ⟨30,⟨true,10342,26⟩⟩,
  ⟨47,⟨true,10482,26⟩⟩,
  ⟨37,⟨false,10486,26⟩⟩,
  ⟨31,⟨true,10486,26⟩⟩,
  ⟨22,⟨false,10558,20⟩⟩,
  ⟨32,⟨true,10558,20⟩⟩,
  ⟨11,⟨false,10569,26⟩⟩,
  ⟨49,⟨true,10569,26⟩⟩,
  ⟨51,⟨true,10891,20⟩⟩,
  ⟨3,⟨true,10921,20⟩⟩,
  ⟨42,⟨false,11070,20⟩⟩,
  ⟨28,⟨true,11070,20⟩⟩,
  ⟨58,⟨false,11131,26⟩⟩,
  ⟨12,⟨true,11131,26⟩⟩,
  ⟨14,⟨true,11199,26⟩⟩,
  ⟨38,⟨false,11264,20⟩⟩,
  ⟨16,⟨true,11264,20⟩⟩,
  ⟨48,⟨true,11291,26⟩⟩,
  ⟨35,⟨true,11502,26⟩⟩,
  ⟨45,⟨true,11590,26⟩⟩,
  ⟨36,⟨false,11720,26⟩⟩,
  ⟨18,⟨true,11720,26⟩⟩,
  ⟨5,⟨false,11883,20⟩⟩,
  ⟨63,⟨true,11883,20⟩⟩,
  ⟨50,⟨true,12677,20⟩⟩,
  ⟨39,⟨false,12698,20⟩⟩,
  ⟨29,⟨true,12698,20⟩⟩,
  ⟨33,⟨true,12756,26⟩⟩,
  ⟨46,⟨true,12874,20⟩⟩,
  ⟨60,⟨true,13079,26⟩⟩,
  ⟨62,⟨true,13517,26⟩⟩,
  ⟨19,⟨true,13916,26⟩⟩,
  ⟨2,⟨true,14191,26⟩⟩,
  ⟨61,⟨true,14263,20⟩⟩,
  ⟨44,⟨true,14274,26⟩⟩,
  ⟨1,⟨true,14775,20⟩⟩,
  ⟨17,⟨true,14836,26⟩⟩,
  ⟨13,⟨true,14969,20⟩⟩,
  ⟨15,⟨true,15425,26⟩⟩,
  ⟨34,⟨true,15588,20⟩⟩,
  ⟨0,⟨true,16403,20⟩⟩]

def bias (g : Flux) (s : Slot) : Bool :=
  ((g.run ⟨false,s.begin,s.begin⟩).turn s.begin).high

def Blend (g : Flux) (s : Slot) (z : Triple) : Prop :=
  let a := z.turn s.begin
  let b := (g.run z).turn s.begin
  a.addr=false → b.high=(a.high ^^ a.low ^^ bias g s)

instance (g : Flux) (s : Slot) (z : Triple) : Decidable (Blend g s z) := by
  unfold Blend;infer_instance

private def allCases (s : Entry) (x y : Nat) : Bool :=
  decide (∀ a u v : Bool,
    let z := Triple.mk a u v
    let e := ((Flux.ofNat s.g).run z).turn s.clock.begin
    extract x z.index=e.write ∧ extract y z.index=e ∧ Blend (Flux.ofNat s.g) s.clock z)

private def scan (r t : Nat) : List Entry → Bool
  | [] => true
  | c::cs =>
    let d := c.clock.put
    let x := execute r (d-t)
    decide (t≤d ∧ c.clock.get+6515≤d ∧ d+c.clock.duration≤18525 ∧
       (c.clock.duration=20 ∨ c.clock.duration=26)) &&
      allCases c x (execute x c.clock.duration) && scan x d cs

private def boot := 0xffff0000ffffffff00ff0000ff00ffffffff0fcca5

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
private theorem boot_ok : boot=execute initial 6000 := by
  have a : execute initial 3000=0xffff0000ff00ff00000000ff00ffffff000000f0c355 := by decide +kernel
  rw [show 6000=3000+3000 by rfl,← execute_add,a]
  decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 40000000 in
private theorem trace_ok : scan boot 6000 table=true := by decide +kernel

private theorem complete : ∀ k : Fin 64, table.any (fun e => decide (e.g=k.val))=true := by
  decide +kernel

private theorem checked {r t : Nat} {cs : List Entry} {s : Entry}
    (h : scan r t cs=true) (eq : r=execute initial t) (mem : s ∈ cs) :
    s.clock.get+6515≤s.clock.put ∧ s.clock.endTime≤18525 ∧
    (s.clock.duration=20 ∨ s.clock.duration=26) ∧
    allCases s (execute initial s.clock.put) (execute initial s.clock.endTime)=true := by
  induction cs generalizing r t with
  | nil => simp at mem
  | cons c cs ih =>
    rw [scan,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    have a : execute r (c.clock.put-t)=execute initial c.clock.put := by
      rw [eq,execute_add,Nat.add_sub_of_le h.1.1.1]
    rcases List.mem_cons.mp mem with same|mem
    · subst s
      rw [a,execute_add] at h
      exact ⟨h.1.1.2.1,h.1.1.2.2.1,h.1.1.2.2.2,h.1.2⟩
    exact ih h.2 a mem

structure Fits (g : Flux) (s : Slot) : Prop where
  order : s.get+6515≤s.put
  bound : s.endTime≤18525
  length : s.duration=20 ∨ s.duration=26
  values : ∀ z : Triple, let e := (g.run z).turn s.begin
    extract (execute initial s.put) z.index=e.write ∧
      extract (execute initial s.endTime) z.index=e ∧ Blend g s z

theorem hasClock (g : Flux) : ∃ s, Fits g s := by
  obtain ⟨c,m,a⟩ := List.any_eq_true.mp (complete ⟨g.index,g.code.1⟩)
  simp only [decide_eq_true_eq] at a
  obtain ⟨lo,hi,d,ok⟩ := checked trace_ok boot_ok m
  refine ⟨c.clock,lo,hi,d,?_⟩
  rw [allCases,decide_eq_true_eq,a,g.code.2] at ok
  rintro ⟨u,v,w⟩
  exact ok u v w

variable {x y : Row} {j : Int} {p : Nat} {s : Slot}

theorem Fits.matching (h : Fits (action x j p) s) (a : Power x j)
    (e : Rightmost (frame x p) x j) (b : Above y x j) :
    reg (frame y s.put) j = (reg (frame (frame y p) s.get) j).write ∧
    reg (frame y s.endTime) j = reg (frame (frame y p) s.get) j := by
  obtain ⟨q,z⟩ := propagate e b
  have fit := h.bound
  unfold Slot.endTime at fit
  have l := (a.copy q).phase s.begin
  rw [z] at l
  rw [Orbit.exact_run (a.copy b) (show s.put≤18525 by omega),
      Orbit.exact_run (a.copy b) h.bound,Slot.get,l.1]
  have v := h.values (reg y j)
  exact ⟨v.1,v.2.1⟩

theorem Fits.write (h : Fits (action x j p) s) (a : Power x j)
    (e : Rightmost (frame x p) x j) (b : Above y x j) :
    reg (frame y s.endTime) j=(reg (frame y s.put) j).write := by
  obtain ⟨u,v⟩ := h.matching a e b
  rw [v,u,(twice _).1]

end Rule30.Rotor.Retain
