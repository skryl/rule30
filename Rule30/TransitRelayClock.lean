import Rule30.TransitRelayMachine

/-!
The common output is followed three ticks later by a nearest-one
scan. Its first three storage rays are the very same three literal
sites that ran the program. The remaining addresses reach arbitrarily
far to the left.
-/
namespace Rule30.Transit.Relay
open Ruler (frame)
open HeadContact (Train)

variable {x y : Row} {d : Bits} {w z : Nat}

theorem Merged.issue (m : Merged x d) : Panel (frame x 3) (launch d) := by
  have a := Panel.after m 3
  rw [Relay.issue] at a
  exact a

theorem Panel.same (a : Panel x w) (b : Panel y z) (n : Nat)
    (eq : w >>> n=z >>> n) (i : Int) (lo : n≤i) : x i=y i := by
  have e := congrArg (fun v => Nat.testBit v (i.toNat-n)) eq
  rw [a.cell _ (by omega),b.cell _ (by omega)]
  simp only [Nat.testBit_shiftRight,show n+(i.toNat-n)=i.toNat by omega] at e
  exact e

theorem Panel.last (a : Panel x w) (b : Panel y z) (n : Nat)
    (eq : w >>> (n+1)=z >>> (n+1)) (ne : w.testBit n≠z.testBit n) :
    Rightmost x y n :=
  ⟨by rw [a n,b n];exact ne,fun i hi => a.same b _ eq i (by omega)⟩

theorem seed.issued : Panel (frame seed 256) 0x781838 := by
  rw [show 256=253+3 by rfl,Ruler.add]
  exact seed.first.issue

def clock : Train where
  seed := seed
  site := 4
  period := 256
  active := by decide
  start := seed.edge
  ready := fun j hi => seed.issued.same (row.panel 0x781830) 4 (by decide) j hi

theorem rays : Front.Rays seed 256 clock.ray := by
  intro i
  have h : Rightmost (clock.phase (2^i*1)) clock.seed (clock.ray i) := by
    have := (clock.bounds i).1
    exact ⟨by rw [clock.value,clock.start.2 _ (by unfold Train.ray;omega)];decide,
      clock.armed i 1⟩
  rw [Nat.mul_one] at h
  exact h

set_option maxRecDepth 5000 in
theorem sites : clock.ray 0=3 ∧ clock.ray 1=1 ∧ clock.ray 2=0 := by
  have a : Panel seed 0x781830 := row.panel _
  have b : Panel (frame seed 512) 0x781832 := by
    have h := a.after 512
    rw [show Packet.evolve 0x781830 512=0x781832 by decide +kernel] at h
    exact h
  have c : Panel (frame seed 1024) 0x781831 := by
    have h := a.after 1024
    rw [show Packet.evolve 0x781830 1024=0x781831 by decide +kernel] at h
    exact h
  exact ⟨(rays 0).unique (seed.issued.last a 3 (by decide) (by decide)),
    (rays 1).unique (b.last a 1 (by decide) (by decide)),
    (rays 2).unique (c.last a 0 (by decide) (by decide))⟩

theorem distances :
    clock.distance 0=1 ∧ clock.distance 1=3 ∧ clock.distance 2=4 := by
  obtain ⟨a,b,c⟩ := sites
  unfold Train.ray at a b c
  rw [show clock.site=4 by rfl] at a b c
  omega

def State.scan (s : State) (g : Gate) := frame (s.result g) 3

theorem State.installed (s : State) (g : Gate) :
    s.scan g=clock.install (s.rank g) := by
  change frame (s.result g) 3=frame seed (256*(s.rank g+1))
  rw [s.result_row,← Ruler.add]
  apply congrArg (frame seed)
  omega

end Rule30.Transit.Relay
