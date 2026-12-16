import Rule30.CompassBellApertureSevenSoundPortRivetFreeClock

/-! Once the fixed ten-cell western slab is present, the clock
will reach the next gate for every eastern continuation. The five
adjacent eastern sites determine the outcome five ticks later. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Free

def test (p q r s t : Bool) := !p && (q || r || !(s || t))

def answer (x : Row) := test (x 1) (x 2) (x 3) (x 4) (x 5)
def rank (x : Row) := !x 1 && !x 2

def block (z u i : Nat) :=
  (evolve (Plan.Packed.join 1 10 471 z) u).testBit (5-u+i)

theorem phases : ∀z : Fin 32, ∀u : Fin 6,
    mark (block z.val u.val 0) (block z.val u.val 1)
      (block z.val u.val 2) (block z.val u.val 3)=decide ((20+u.val)%13=12) ∧
    narrow (block z.val u.val 0) (block z.val u.val 1)
      (block z.val u.val 2)=decide ((20+u.val)%26=25) := by decide +kernel

theorem truth : ∀z : Fin 32,
    block z.val 5 4=test (z.val.testBit 0) (z.val.testBit 1)
      (z.val.testBit 2) (z.val.testBit 3) (z.val.testBit 4) ∧
    block z.val 5 3=(!z.val.testBit 0 && !z.val.testBit 1) := by decide +kernel

variable {x : Row} {z u : Nat}

theorem five (x : Row) : ∃z : Fin 32,Has x 1 5 z.val := by
  refine ⟨⟨_,Plan.Packed.pack_lt (fun i=>x (1+↑i)) 5⟩,?_⟩
  intro i l
  simp [Plan.Packed.pack_bit,l]

theorem cone (h : Has x (-9) 10 471) (a : Has x 1 5 z) (l : u≤5)
    (i : Nat) (g : i<5) : run x u (-4+↑i)=block z u i := by
  have e := ((h.append a).after (m:=15-2*u) u (by omega)) (5-u+i) (by omega)
  rw [show (-9:Int)+↑u+↑(5-u+i:Nat)= -4+↑i by omega] at e
  exact e.symm

theorem late (h : Has x (-9) 10 471) (l : u≤5) : Frame (run x u) (20+u) := by
  obtain ⟨z,a⟩ := five x
  have d := cone h a l
  change mark (run x u (-4+↑(0:Nat))) (run x u (-4+↑(1:Nat)))
    (run x u (-4+↑(2:Nat))) (run x u (-4+↑(3:Nat)))=_ ∧
    narrow (run x u (-4+↑(0:Nat))) (run x u (-4+↑(1:Nat))) (run x u (-4+↑(2:Nat)))=_
  rw [d 0 (by decide),d 1 (by decide),d 2 (by decide),d 3 (by decide)]
  exact phases z ⟨u,by omega⟩

theorem pending (h : Has x (-9) 10 471) (l : u<5) : run x u (-3)=true := by
  have p : ∀z : Fin 32,∀r : Fin 5,block z.val r.val 1=true := by decide +kernel
  obtain ⟨z,a⟩ := five x
  exact (cone h a (Nat.le_of_lt l) 1 (by decide)).trans (p z ⟨u,l⟩)

theorem respond (h : Has x (-9) 10 471) :
    run x 5 0=answer x ∧ run x 5 (-1)=rank x := by
  obtain ⟨z,a⟩ := five x
  have d := cone h a (show 5≤5 by decide)
  obtain ⟨v,w⟩ := truth z
  rw [a 0 (by decide),a 1 (by decide),a 2 (by decide),a 3 (by decide),a 4 (by decide)] at v
  rw [a 0 (by decide),a 1 (by decide)] at w
  exact ⟨(d 4 (by decide)).trans v,(d 3 (by decide)).trans w⟩

end Free

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
