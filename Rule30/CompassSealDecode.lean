import Rule30.CompassSealPayload

/-!
The two indices on an ordinary row suffice. Decode the initial
program and input from the first. Decode the consumed prefix and
remaining tape from the second. Repack to reject malformed words.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Seal

open Pulse (Word)
open Plan (Target)

def program (old : Nat) := Bell.decoder (Bell.endData (old-1)).2

def tape (old : Nat) := Bell.read 0 (old-1)

def address (e : Nat) := Span.position (64*e) 32/6

def body (e : Nat) := Span.content (64*e) 32

def unpack (e : Nat) : Word × Word :=
  let d := body e
  let i := address e
  ((Bell.bits (Bell.endData d).2).take i,Bell.read i d)

def verify (old now : Nat) :=
  let p := program old
  let w := tape old
  let (u,v) := unpack now
  (now == serial p u v) && check p 0 w u v

variable (p : Target) (w u v : Word)

theorem root : initial p w-1=Bell.body p (Bell.program p) 0 w := by
  rw [initial,Bell.launch,show Bell.unit 0=1 from rfl,Nat.one_mul,Nat.add_sub_cancel]

theorem installed : program (initial p w)=p := by
  rw [program,root,Bell.boundary,Bell.compiled]

theorem source : tape (initial p w)=w := by
  rw [tape,root,Bell.recovered]

theorem layout :
    address (serial p u v)=u.length ∧
    body (serial p u v)=Bell.body p (payload p u) u.length v := by
  let z := payload p u
  let j := u.length
  have h : Span.covers (Bell.row p z j v) (64*serial p u v+2) :=
    fun _ k => (Beam.edge (serial p u v)).2 _ (by omega)
  have g := Bell.address p z j v h
  have f := Bell.content p z j v h
  rw [Bell.measure p z j v h] at g f
  refine ⟨?_,f⟩
  exact (congrArg (·/6) g).trans (Nat.mul_div_cancel_left _ (by decide))

theorem read : unpack (serial p u v)=(u,v) := by
  obtain ⟨a,d⟩ := layout p u v
  simp only [unpack,a,d,Bell.boundary,Bell.recovered,payload,Bell.bitString]
  simp

theorem injective {x y : Word} (h : serial p u v=serial p x y) : u=x ∧ v=y := by
  have q := read p u v
  rw [h,read] at q
  exact Prod.mk.inj q.symm

theorem verified (e : Nat) :
    verify (initial p w) e=true ↔ ∃ u v, e=serial p u v ∧ check p 0 w u v=true := by
  simp only [verify,installed,source,Bool.and_eq_true,beq_iff_eq]
  constructor
  · exact fun h => ⟨_,_,h⟩
  rintro ⟨u,v,rfl,h⟩
  rw [read]
  exact ⟨rfl,h⟩

end Rule30.Rotor.Front.Pair.Compass.Seal
