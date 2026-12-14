import Rule30.Quad.WaveProgram

/-! A freshly written selector determines the next carry address.
At that carry two arbitrary data cells receive an exclusive update.
A third cell reads whichever member changed. -/
namespace Rule30.Quad.Wave.Panel
open Ruler Packet Plan.Packed Glider

structure Reg where
  d : Bool
  e : Bool
  f : Bool
  deriving DecidableEq

def regs (x : Row) (j : Int) : Reg := ⟨x (j-4),x (j-5),x (j-6)⟩

def Reg.pack (r : Reg) := 4*r.d.toNat+2*r.e.toNat+r.f.toNat

def Reg.select (r : Reg) (a : Bool) := if a then r.d else r.e

def Reg.store (r : Reg) (a : Bool) : Reg :=
  ⟨r.d ^^ a,r.e ^^ !a,r.f ^^ (!a && !r.d)⟩

def Reg.close (r : Reg) (a : Bool) : Reg :=
  ⟨r.d ^^ a,!r.e,r.f ^^ (if a then r.d else !r.d)⟩

def Reg.read (r : Reg) (a : Bool) : Reg :=
  ⟨r.d ^^ a,!r.e,r.f ^^ (if a then true else r.d ^^ r.e)⟩

def Reg.next (r : Reg) (a : Bool) : Reg :=
  ⟨r.d,r.e ^^ a,r.f ^^ (a && !r.d)⟩

def code (a z : Bool) := 0x400204*16+4+2*a.toNat+z.toNat

def Top (x : Row) (j : Int) (a z : Bool) := ∀ n,Has x (j-3) n (code a z)

abbrev Armed (x : Row) (j : Int) (a : Bool) := Top x j a true
abbrev Routed (x : Row) (j : Int) (a : Bool) := Top x j a (!a)

variable {x y : Row} {j : Int} {a z : Bool} {r : Reg} {k m n t : Nat}

theorem Top.bits (h : Top x j a z) : cells x j=⟨false,true,a,z⟩ := by
  apply unpack
  exact (h 4).replace (Nat.le_refl _) (by cases a <;> cases z <;> decide)

theorem Top.copy (h : Top x j a z) (f : ∀ i≥j-3,y i=x i) : Top y j a z := by
  intro n i hi
  rw [f _ (by omega)]
  exact h n i hi

theorem packed (x : Row) (j : Int) : Has x (j-6) 3 (regs x j).pack := by
  have e : ∀ v : Reg,v.pack.testBit 0=v.f ∧ v.pack.testBit 1=v.e ∧
      v.pack.testBit 2=v.d := by
    rintro ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide
  intro i hi
  have a := e (regs x j)
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with h|h|h
  · rw [h,show j-6+↑(0:Nat)=j-6 by omega];exact a.1
  · rw [h,show j-6+↑(1:Nat)=j-5 by omega];exact a.2.1
  rw [h,show j-6+↑(2:Nat)=j-4 by omega];exact a.2.2

theorem unpacked (h : Has x (j-6) 3 r.pack) : regs x j=r := by
  have a := h 0 (by decide)
  have b := h 1 (by decide)
  have c := h 2 (by decide)
  rw [show j-6+↑(0:Nat)=j-6 by omega] at a
  rw [show j-6+↑(1:Nat)=j-5 by omega] at b
  rw [show j-6+↑(2:Nat)=j-4 by omega] at c
  rw [regs,←a,←b,←c]
  obtain ⟨k,l,p⟩ := r
  cases k <;> cases l <;> cases p <;> rfl

def change (w : Nat) (r : Reg) (t : Nat) := evolve (join 1 3 r.pack w) t

theorem full (h : ∀ n,Has x (j-3) n k) (t n : Nat) :
    Has (frame x t) (j-6) n (change k (regs x j) t) := by
  have g := h (n+2*t)
  rw [show j-3=j-6+↑(3:Nat) by omega] at g
  exact after ((packed x j).append g) _ (by omega)

theorem evolve_top (h : ∀ n,Has x (j-3) n k) (t n : Nat) :
    Has (frame x t) (j-3) n (evolve k t) :=
  after (h (n+2*t)) t (Nat.le_refl _)

theorem calculate (h : ∀ n,Has x (j-3) n k)
    (g : agree 3 (change k (regs x j) t) r.pack=true) : regs (frame x t) j=r :=
  unpacked ((full h t 3).replace (Nat.le_refl _) g)

set_option maxRecDepth 11000
set_option maxHeartbeats 1700000

private theorem halfCheck (a : Bool) (r : Reg) :
    agree 3 (change (code a true) r 2048) (r.store a).pack=true ∧
    agree 3 (change (code a (!a)) r 2048) (r.close a).pack=true := by
  obtain ⟨d,e,f⟩ := r
  cases a <;> cases d <;> cases e <;> cases f <;> decide +kernel

private theorem readCheck (a : Bool) (r : Reg) :
    agree 3 (change (code a (!a)) r 1796) (r.read a).pack=true := by
  obtain ⟨d,e,f⟩ := r
  cases a <;> cases d <;> cases e <;> cases f <;> decide +kernel

theorem store (h : Armed x j a) :
    Routed (frame x 2048) j a ∧ regs (frame x 2048) j=(regs x j).store a := by
  have e : evolve (code a true) 2048=code a (!a) := by cases a <;> decide +kernel
  refine ⟨fun n => ?_,calculate h (halfCheck _ _).1⟩
  rw [←e]
  exact evolve_top h _ _

theorem close (h : Routed x j a) :
    Armed (frame x 2048) j a ∧ regs (frame x 2048) j=(regs x j).close a := by
  have e : evolve (code a (!a)) 2048=code a true := by cases a <;> decide +kernel
  refine ⟨fun n => ?_,calculate h (halfCheck _ _).2⟩
  rw [←e]
  exact evolve_top h _ _

theorem read (h : Routed x j a) :
    cells (frame x 1796) j=⟨false,true,a,true⟩ ∧ regs (frame x 1796) j=(regs x j).read a := by
  refine ⟨unpack ((evolve_top h 1796 4).replace (Nat.le_refl _) ?_),calculate h (readCheck _ _)⟩
  cases a <;> decide +kernel

private theorem shortCheck (a : Bool) (r : Reg) :
    let u := change (code a (!a)) r 22
    let v := change (code a (!a)) r 236
    u.testBit 0=(r.f ^^ r.select a) ∧
    v.testBit 0=(r.f ^^ !r.d) ∧ v.testBit 1=(r.e ^^ r.d) := by
  obtain ⟨d,e,f⟩ := r
  cases a <;> cases d <;> cases e <;> cases f <;> decide +kernel

theorem reply (h : Routed x j a) :
    delta x 22 (j-6)=(regs x j).select a ∧
      delta x 236 (j-6)=(!x (j-4)) ∧ delta x 236 (j-5)=x (j-4) := by
  have y := full h 22 1 0 (by decide)
  have u := full h 236 2 0 (by decide)
  have v := full h 236 2 1 (by decide)
  have g := shortCheck a (regs x j)
  rw [show j-6+↑(0:Nat)=j-6 by omega,g.1] at y
  rw [show j-6+↑(0:Nat)=j-6 by omega,g.2.1] at u
  rw [show j-6+↑(1:Nat)=j-5 by omega,g.2.2] at v
  simp only [regs] at y u v
  simp [delta,←y,←u,←v,regs]

end Rule30.Quad.Wave.Panel
