import Rule30.BobbinLogicTailPrimeEpochProgramRun
import Rule30.BobbinLogicTailPrimeEpochLayers

/-!
The installed program updates the same growing data register on every
beat. In four-beat mode each programmed high compares the live low
digit with the preserved tag to decide whether to toggle the second
digit. In eight-beat mode the second raw cell uses the previous first
cell. The proofs do not restrict any higher initial cells.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Program
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Grid.Revisit.Visit

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

variable {s t : Tape} {p : Mode} {d m : Nat}

def digitsAt (s : Tape) := (s 1 ^^ s 2,!s 2)

def modify (n : Nat) (c : Bool) (q : Bool × Bool) :=
  (q.1 ^^ n.testBit 0,
   q.2 ^^ n.testBit 0 ^^ n.testBit 1 ^^ ((q.1 ^^ c) && n.testBit 2))

theorem decoded (h : Correct p s t) (k : keep p=true) :
    tag t=tag s ∧ digitsAt t=modify (op p) (tag s) (digitsAt s) := by
  have e : ∀a b c x y z i j l : Bool,
      (x,y)=(a ^^ i,b ^^ j ^^ (a && l)) → (x ^^ y ^^ z)=(a ^^ b ^^ c) →
      (y ^^ z,!z)=((b ^^ c) ^^ i, !c ^^ i ^^ j ^^ (((b ^^ c) ^^ (a ^^ b ^^ c)) && l)) := by
    decide +kernel
  exact ⟨h.2 k,e _ _ _ _ _ _ _ _ _ h.1 (h.2 k)⟩

theorem pair (u : Fin 64) (s : Tape) (i : Nat) :
    let x := actual (.pair u) s i
    let y := actual (.pair u) s (i+1)
    let j := if i%2=0 then u.val%8 else u.val/8
    tag y=tag x ∧ digitsAt y=modify j (tag x) (digitsAt x) := by
  obtain ⟨e,h⟩ := pairAt u i
  have z := decoded (execute (.pair u) s i) h
  rw [e] at z
  exact z

theorem four (u : Fin 16) (s : Tape) (i : Nat) :
    let x := actual (.four u) s i
    let y := actual (.four u) s (i+1)
    let q := digitsAt x
    tag y=tag x ∧ digitsAt y=
      (if u.val.testBit (i%4) then (q.1,q.2 ^^ (q.1 == tag x)) else (!q.1,q.2)) := by
  have t : ∀ (c a b r : Bool), modify (if r then 6 else 3) c (a,b)=
      (if r then (a,b ^^ (a == c)) else (!a,b)) := by decide +kernel
  obtain ⟨e,h⟩ := fourAt u i
  obtain ⟨g,z⟩ := decoded (execute (.four u) s i) h
  rw [e] at z
  exact ⟨g,z.trans (t _ _ _ _)⟩

theorem eight (u : Fin 256) (s : Tape) (i : Nat) :
    let x := actual (.eight u) s i
    let y := actual (.eight u) s (i+1)
    (y 0,y 1)=(if u.val.testBit (i%8) then (x 0,x 1 ^^ x 0 ^^ true)
      else (!x 0,x 1 ^^ x 0)) := by
  have t : ∀ (a b r : Bool), perform (if r then 6 else 5) a b=
      (if r then (a,b ^^ a ^^ true) else (!a,b ^^ a)) := by decide +kernel
  have h := (execute (.eight u) s i).1
  rw [eightAt] at h
  exact h.trans (t _ _ _)

theorem reset (p : Mode) (s : Tape) : Layers.Rest (tape 168 (word p) s) 168 16 := by
  change Same 168 (Three.western (Ruler.frame (row p s) (24*8))) (tape 168 (word p) s)
  rw [forever,returns,row,source,(Quad.Pulse.Beat.Toggle.installed _).2]
  exact (low _ _ _).trans (low _ _ _).symm

/-- A single finite nonempty register supplies all levels at once.
The 192-tick observation clock repeats the installed program. -/
theorem levels (p : Mode) (h : Edge s d) (k : Nat) :
    ∃n≤d+384*2^k,
      (∀t, register 168 (row p s) t n≠register 168 (row p s) (192*2^k+t) n) ∧
      ∀t i j, Same (n+1) (register 168 (row p s) (192*i+t))
          (register 168 (row p s) (192*j+t)) ↔ i%2^(k+1)=j%2^(k+1) := by
  obtain ⟨n,l,u,g⟩ := Layers.levels (reset p s) (by decide) (d:=d)
    (by rw [tape,Rec.tail];exact h) k
  exact ⟨n,l,fun t => (u t).2,g⟩

theorem retained (p : Mode) (i : Nat) :
    Same m (register 168 (row p s) i) (register 168 (row p t) i) ↔ Same m s t := by
  have z := (low 168 (word p) s).trans (low 168 (word p) t).symm
  have h : Same 168 (Three.western (row p s)) (Three.western (row p t)) := by
    rw [row,row,source,source,(Quad.Pulse.Beat.Toggle.installed _).2,
      (Quad.Pulse.Beat.Toggle.installed _).2]
    exact z
  have a : Three.East (row p s) 4 := east _ _ _
  have b : Three.East (row p t) 4 := east _ _ _
  rw [register,register,Quad.Pulse.Beat.Toggle.action a,
    Quad.Pulse.Beat.Toggle.action b,Layers.cut (fillLocalMany h _),
    Resume.sameFill,←Layers.cut h]
  rw [row,row,source,source,(Quad.Pulse.Beat.Toggle.installed _).2,
    (Quad.Pulse.Beat.Toggle.installed _).2,tape,tape,Rec.tail,Rec.tail]

/-- All programs use the same data coordinates and the same widths
for transporting the original Epoch count classes. -/
theorem transport (k : Nat) :
    ∃m≤48*2^(k+4), 4≤m ∧ ∀p t i j b c,
      Same m (register 168 (row p (stored i b empty)) t)
        (register 168 (row p (stored j c empty)) t) ↔
      (2*i+b.toNat)%2^(k+5)=(2*j+c.toNat)%2^(k+5) := by
  obtain ⟨m,l,g,h⟩ := classes k
  exact ⟨m,l,g,fun _ _ _ _ _ _ => (retained _ _).trans (h _ _ _ _)⟩

end Field.Pair.Prime.Epoch.Half.Memory.Program
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
