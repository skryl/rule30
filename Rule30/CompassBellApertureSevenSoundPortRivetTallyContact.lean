import Rule30.CompassBellApertureSevenSoundPortRivetTallyControl

/-! Four possible 20-bit words reach the contact. Two force a
permanent lock. The other two travel to the next station. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Tally

def word (m g : Bool) : Nat :=
  if g then (if m then 0x51b10 else 0x9010) else (if m then 0x519b8 else 0x92b8)

structure Contact (x : Row) (d : Int) (m g : Bool) : Prop where
  lower : Lower x d 8
  code : Has x (d+1) 20 (word m g)

variable {x : Row} {d : Int} {p : Data} {g m : Bool}

def segment (p : Data) (g : Bool) := Plan.Packed.join 1 5 0xb (frame p g)

theorem Control.packed (h : Control x d p g) : Has x (d-4) 30 (segment p g) := by
  have a : Has x (d-4) 5 0xb := by
    have check : ∀i : Fin 5,(0xb:Nat).testBit i.val=ground 3 (4-i.val) := by decide +kernel
    intro i l
    rw [show d-4+i=d-↑(4-i:Nat) by omega,h.lower]
    exact check ⟨i,l⟩
  exact a.append (by rw [show d-4+↑(5:Nat)=d+1 by omega];exact h.code)

theorem Control.contact (h : Control x d p g) :
    trace x d 3 5 ∧ Contact (run x 5) d (unequal p) g := by
  have verify : ∀a b g : Bool,∀i : Fin 5, Canal.clock (3+i.val)=false →
      (evolve (segment (a,b) g) i.val).testBit (5-i.val)=false := by decide +kernel
  have dark (i : Nat) (l : i<5) (v : Lower (run x i) d (3+i)) :
      ¬hit (run x i) d := by
    rintro ⟨s,r⟩
    have e := h.packed.after (m:=6) i (by omega) (5-i) (by omega)
    rw [show d-4+↑i+↑(5-i:Nat)=d+1 by omega,r] at e
    exact Bool.false_ne_true ((verify p.1 p.2 g ⟨i,l⟩ (v.current.symm.trans s)).symm.trans e)
  have fit (i : Nat) (l : i≤5) : Lower (run x i) d (3+i) := by
    induction i with
    | zero => exact h.lower
    | succ i ih =>
      have v := ih (by omega)
      exact v.next (dark i l v)
  refine ⟨⟨fun i l=>⟨fit i (by omega),dark i l (fit i (by omega))⟩,fit 5 (by decide)⟩,
    fit 5 (by decide),?_⟩
  have e := h.packed.after (m:=20) 5 (by decide)
  rw [show d-4+↑(5:Nat)=d+1 by omega] at e
  exact e.replace (by decide) (by rcases p with ⟨u,v⟩;cases u <;> cases v <;> cases g <;> decide +kernel)

theorem Contact.bits (h : Contact x d m g) :
    x (d+1)=false ∧ x (d+2)=false ∧ x (d+3)=false ∧ x (d+4)=(!g) := by
  have e : x (d+1)=(word m g).testBit 0 := by simpa using (h.code 0 (by decide)).symm
  rw [e,show d+2=d+1+↑(1:Nat) by omega,show d+3=d+1+↑(2:Nat) by omega,
    show d+4=d+1+↑(3:Nat) by omega,←h.code 1 (by decide),←h.code 2 (by decide),←h.code 3 (by decide)]
  clear h e
  cases m <;> cases g <;> decide

def near (x : Row) (d : Int) : Row := fun i=> x (d+i)

theorem nearRun (x : Row) (d : Int) (t : Nat) : run (near x d) t=near (run x t) d := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    rw [run,run,ih]
    simp only [near,Rule30.step,Int.add_sub_assoc,Int.add_assoc]

theorem Contact.localReady (h : Contact x d m g) :
    Reef.Ready (near x d) ∧ Reef.read (near x d)=g := by
  obtain ⟨a,b,c,e⟩ := h.bits
  refine ⟨⟨?_,a,by simp [near,c]⟩,?_⟩
  · intro i
    rw [near,show d+(0-↑i)=d-↑i by omega,h.lower]
  simp [Reef.read,near,b,e,Free.check]

end Tally

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
