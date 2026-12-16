import Rule30.PentaSpliceChimePrefix

/-! The first 111 cells of the western field are fixed by the
current mode and operand, and the following operand. The register
supplies the remaining eight bits used in the scan. -/
namespace Rule30.Penta.Splice.Chime
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
variable {x y : Row} {p b c d : Bool} {z : Tape} {i : Nat}

def first : Bool → Bool → Bool → Nat
  | false,false,false => 0x224a501a3ad47797e74be61aacdb
  | false,false,true  => 0x224a501a3ad47797e74be61def32
  | false,true,false  => 0x624a501a3ad47797e74be61aacdb
  | false,true,true   => 0x624a501a3ad47797e74be61def32
  | true,false,false  => 0x224a5019e687ccac5703f5631297
  | true,false,true   => 0x224a5019e687ccac5703f5670a44
  | true,true,false   => 0x624a5019e687ccac5703f5631297
  | true,true,true    => 0x624a5019e687ccac5703f5670a44

/-- At the second shielded turn the shifted frame leaves two
fixed bits of the short instruction outside the western prefix. -/
private def second (a : Nat) := join 1 92 (evolve a 13) 2

private def validate (p b c : Bool) : Prop :=
  let a := first p b c
  let v := second a
  let w := evolve v 13
  let x := evolve w 13
  let y := evolve x 13
  agree 19 (a >>> 92) (Five.code b)=true ∧
  agree 18 (v >>> 76) (key p false)=true ∧
  agree 19 (w >>> 57) 140453=true ∧
  agree 19 (x >>> 38) 140453=true ∧
  agree 19 (y >>> 19) 140453=true ∧
  agree 19 (evolve y 13) (Five.code c)=true

private theorem checked (p b c : Bool) : validate p b c := by
  unfold validate
  cases p <;> cases b <;> cases c <;> decide +kernel

private theorem old (b : Bool) : (Dense.cmd (Five.code b)).Safe :=
  Dense.shielded ((show ∀v : Bool,Dense.safe (Five.code v)=true by decide +kernel) b)

theorem block (h : Strip y 19 (Five.code c)) (p b : Bool) :
    Strip (deck p b y) 111 (first p b c) := by
  let a := first p b c
  let v := second a
  let w := evolve v 13
  let x := evolve w 13
  let z := evolve x 13
  have q : (Dense.cmd 140453).Safe := old false
  obtain ⟨m,n,o,r,s,t⟩ := checked p b c
  have a1 := reverse (a:=z) q h s t
  have a2 := reverse (a:=x) q a1 r (by exact beq_self_eq_true _)
  have a3 := reverse (a:=w) q a2 o (by exact beq_self_eq_true _)
  have a4 : Strip (short p y) 94 v :=
    reverse (a:=v) (guard p) a3 n (by exact beq_self_eq_true _)
  have a5 : Strip (west p y) 92 (evolve a 13) := by
    intro i l
    rw [west,show -↑(92:Nat)+↑i-2= -↑(94:Nat)+↑i by omega,←a4 i (by omega)]
    have h := Plan.Packed.join_left (L:=1) (x:=evolve a 13) (y:=2)
      (j:=0) (by decide) l
    simpa [Plan.Packed.bit] using h.symm
  exact reverse (a:=a) (old b) a5 m (by exact beq_self_eq_true _)

def start (p b c d : Bool) := join 1 111 (first p b c) (packet (state d))

theorem loaded (h : z.live x i d) :
    Has x (-111) 119 (start (z.code i).1 (z.code i).2 (z.code (i+1)).2 d) := by
  have w := (readied (old (z.code (i+1)).2) (z.supply (i+1))).1
  have e := left h.read.base (block (c:=(z.code (i+1)).2) w (z.code i).1 (z.code i).2)
  have a : Has x (-↑(111:Nat)) 111 (first (z.code i).1 (z.code i).2 (z.code (i+1)).2) := e
  exact a.append (m:=8) (b:=packet (state d)) (by simpa using h.data)

end Rule30.Penta.Splice.Chime
