import Rule30.Quad.GliderRewind

/-! Two successive addressed writes, the second using the updated
upper member of the first pair. Both original operands return. A
fourth cell receives the selected intermediate value by XOR. -/
namespace Rule30.Quad.Wave
open Ruler Packet Plan.Packed Glider

structure Bits where
  c : Bool
  b : Bool
  a : Bool
  z : Bool
  deriving DecidableEq

def cells (x : Row) (j : Int) : Bits := ⟨x j,x (j-1),x (j-2),x (j-3)⟩

def Bits.pack (s : Bits) := 8*s.c.toNat+4*s.b.toNat+2*s.a.toNat+s.z.toNat

def Bits.write (s : Bits) : Bits := ⟨!s.c,s.b ^^ !s.c,s.a ^^ s.c,s.z⟩

def Bits.route (v : Bits) : Bits := ⟨!v.c,!v.b,v.a ^^ v.b,v.z ^^ !v.b⟩

def Bits.read (v : Bits) := if v.c then v.b else v.a

def Bits.send (v : Bits) : Bits := ⟨v.c,v.b ^^ v.c,v.a ^^ !v.c,v.z ^^ v.read⟩

theorem Bits.done (s : Bits) :
    s.write.send=⟨!s.c,s.b,s.a,s.z ^^ (if s.c then !s.a else !s.b)⟩ := by
  obtain ⟨c,b,a,z⟩ := s
  cases c <;> cases b <;> cases a <;> rfl

inductive Mode where
  | lead
  | far

def Mode.first : Mode → Nat
  | .lead => 68
  | .far => 130

def Mode.second : Mode → Nat
  | .lead => 154
  | .far => 212

def Mode.finish : Mode → Nat
  | .lead => 1024
  | .far => 250

/-- Thirty copies of the same 17-bit word supply the deep window. -/
def Mode.raw : Mode → Nat
  | .lead => 0x4516f2
  | .far => 3166*((2^510-1)/(2^17-1))

def Mode.remaining (u : Mode) := 2*u.finish-2*u.first
def Mode.later (u : Mode) := evolve u.raw u.first

def Open (x : Row) (j : Int) (u : Mode) := Has x (j+1) (2*u.finish) u.raw
def Written (x : Row) (j : Int) (u : Mode) := Has x (j+1) u.remaining u.later

variable {x y : Row} {j : Int} {u : Mode} {s : Bits} {m n t w : Nat}

theorem packed (x : Row) (j : Int) : Has x (j-3) 4 (cells x j).pack := by
  let s := cells x j
  have e : ∀ v : Bits, v.pack.testBit 0=v.z ∧ v.pack.testBit 1=v.a ∧
      v.pack.testBit 2=v.b ∧ v.pack.testBit 3=v.c := by
    rintro ⟨a,b,c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  intro i hi
  have a := e s
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with h|h|h|h
  · rw [h,show j-3+↑(0:Nat)=j-3 by omega];exact a.1
  · rw [h,show j-3+↑(1:Nat)=j-2 by omega];exact a.2.1
  · rw [h,show j-3+↑(2:Nat)=j-1 by omega];exact a.2.2.1
  rw [h,show j-3+↑(3:Nat)=j by omega];exact a.2.2.2

theorem unpack (h : Has x (j-3) 4 s.pack) : cells x j=s := by
  have a := h 0 (by decide)
  have b := h 1 (by decide)
  have c := h 2 (by decide)
  have d := h 3 (by decide)
  rw [show j-3+↑(0:Nat)=j-3 by omega] at a
  rw [show j-3+↑(1:Nat)=j-2 by omega] at b
  rw [show j-3+↑(2:Nat)=j-1 by omega] at c
  rw [show j-3+↑(3:Nat)=j by omega] at d
  rw [cells,←a,←b,←c,←d]
  obtain ⟨k,l,p,q⟩ := s
  cases k <;> cases l <;> cases p <;> cases q <;> rfl

private theorem calculate (h : Has x (j+1) n w) (ht : 2*t≤n)
    (e : agree 4 (evolve (join 1 4 (cells x j).pack w) t) s.pack=true) :
    cells (frame x t) j=s := by
  rw [show j+1=j-3+↑(4:Nat) by omega] at h
  exact unpack ((after ((packed x j).append h) t (m:=4) (by omega)).replace (Nat.le_refl _) e)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem firstCheck (u : Mode) (s : Bits) :
    agree 4 (evolve (join 1 4 s.pack u.raw) u.first) s.write.pack=true := by
  obtain ⟨a,b,c,d⟩ := s
  cases u <;> cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

private theorem laterCheck (u : Mode) (s : Bits) :
    agree 4 (evolve (join 1 4 s.pack u.later) (u.second-u.first)) s.route.pack=true ∧
    agree 4 (evolve (join 1 4 s.pack u.later) (u.finish-u.first)) s.send.pack=true := by
  obtain ⟨a,b,c,d⟩ := s
  cases u <;> cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem Open.write (h : Open x j u) : cells (frame x u.first) j=(cells x j).write :=
  calculate h (by cases u <;> decide) (firstCheck u _)

theorem Open.later (h : Open x j u) : Written (frame x u.first) j u :=
  after h _ (by cases u <;> decide)

theorem Written.route (h : Written x j u) :
    cells (frame x (u.second-u.first)) j=(cells x j).route :=
  calculate h (by cases u <;> decide) (laterCheck u _).1

theorem Written.send (h : Written x j u) :
    cells (frame x (u.finish-u.first)) j=(cells x j).send :=
  calculate h (by cases u <;> decide) (laterCheck u _).2

theorem Open.route (h : Open x j u) : cells (frame x u.second) j=(cells x j).write.route := by
  have g := h.later.route
  rwa [←add,Nat.add_sub_of_le (show u.first≤u.second by cases u <;> decide),h.write] at g

theorem Open.finish (h : Open x j u) :
    let s := cells x j
    cells (frame x u.finish) j=⟨!s.c,s.b,s.a,s.z ^^ (if s.c then !s.a else !s.b)⟩ := by
  have g := h.later.send
  rwa [←add,Nat.add_sub_of_le (show u.first≤u.finish by cases u <;> decide),
    h.write,Bits.done] at g

theorem Open.keep (h : Open x j u) (e : ∀ i>j,y i=x i) : Open y j u := by
  intro k hk
  rw [e _ (by omega)]
  exact h k hk

theorem Written.keep (h : Written x j u) (e : ∀ i>j,y i=x i) : Written y j u := by
  intro k hk
  rw [e _ (by omega)]
  exact h k hk

end Rule30.Quad.Wave
