import Rule30.CompassBellCrestFocusPath

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Blind
open Packet Plan.Packed

def pick (t : Nat) (p q r s u : Bool) :=
  match t with
  | 0 | 2 | 4 => !s
  | 1 => s || u
  | 3 | 5 => r
  | 7 => !p
  | 11 => p
  | 12 => !q
  | _ => q

def observe (x : Row) (b : Int) (t : Nat) :=
  pick t (x (b+1)) (x (b+2)) (x (b+3)) (x (b+4)) (x (b+5))

theorem trackBits : ∀ v : Bool,∀ t : Fin 10,∀ z∈route v t.val,
    pick t.val (z.testBit 0) (z.testBit 1) (z.testBit 2) (z.testBit 3) (z.testBit 4)=v :=
  by decide +kernel

variable {x : Row} {b : Int} {j t : Nat} {v : Bool}

theorem Track.reads (h : Track x b v t) (r : t<10) : observe x b t=v := by
  obtain ⟨z,p,q⟩ := h
  have u := trackBits v ⟨_,r⟩ z p
  rw [q 0 (by decide),q 1 (by decide),q 2 (by decide),q 3 (by decide),q 4 (by decide)] at u
  rw [show b+1+↑(0:Nat)=b+1 by omega,show b+1+↑(1:Nat)=b+2 by omega,
    show b+1+↑(2:Nat)=b+3 by omega,show b+1+↑(3:Nat)=b+4 by omega,
    show b+1+↑(4:Nat)=b+5 by omega] at u
  exact u

theorem Guard.fire (g : Guard x b 0) (h : Start x b) (e : branch x b=true) :
    hit (run x 11) b := by
  have w := g.track h (t:=11) (by decide)
  rw [e] at w
  obtain ⟨z,q,u⟩ := w
  have y : ∀ n∈route true 11,n.testBit 0=true := by decide +kernel
  have k := u 0 (by decide)
  rw [y z q,Int.natCast_zero,Int.add_zero] at k
  exact ⟨(h.contact (j:=0) (fun i f => by omega)).2.2,k.symm⟩

theorem Guard.readPulse (g : Guard x b 0) (h : Start x b) (s : Pulse (run x 11) b) :
    branch x b=true := by
  have w := g.track h (t:=11) (by decide)
  cases e : branch x b with
  | true => rfl
  | false =>
    rw [e] at w
    obtain ⟨z,q,u⟩ := w
    have f : ∀ n∈route false 11,¬(n.testBit 0=true ∧ n.testBit 3=true) := by decide +kernel
    apply (f z q).elim
    rw [u 0 (by decide),u 3 (by decide),←s.2 0 (by decide),←s.2 3 (by decide)]
    decide +kernel

theorem Guard.carries (g : Guard x b 0) (h : Start x b)
    (s : hit (run x 11) b → Pulse (run x 11) b) (r : t≤11) :
    observe (run x t) b t=branch x b := by
  by_cases u : t<10
  · exact (g.track h (by omega)).reads u
  have k : hit (run x 11) b ↔ branch x b=true := ⟨fun a => g.readPulse h (s a),g.fire h⟩
  apply Bool.eq_iff_iff.mpr
  rw [←k]
  rcases (show t=10 ∨ t=11 by omega) with rfl|rfl
  · exact (h.test (j:=0) (fun i f => by omega)).symm
  rw [hit,(h.contact (j:=0) (fun i f => by omega)).2.2,eq_self_iff_true,true_and]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Blind
