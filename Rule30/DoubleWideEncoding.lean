import Rule30.DoubleWide
import Rule30.DoublePortWideCommand

/-!
Full-row readback and per-instruction observations of the two
low digits of both signed counters. The position of the last
one identifies the layout, without an extra input bit.
-/
namespace Rule30.Double.Wide
open Mask (Table span span_eq first last)
open Stored (distance)
open Rotor.Front.Pair.Compass Ruler
variable (m : Table) (s : State)

def readMask (x : Row) (r : Int) : Table := fun i =>
  run (recall x r (64*(firstDate r-2))) (160-8*i.val) 0

theorem mask : readMask (install m s) ((compiler m).edge m s)=m := by
  funext i
  rw [readMask,install,Compiler.first_edge,Compiler.recover,Compiler.install_atTime,world.after]
  have a := span_eq m s
  have b : (compiler m).origin m s=first m s-2 := rfl
  rw [b,show 64*(first m s-2-2)-64*last m s+↑(160-8*i.val:Nat)=
    -↑(distance m s+(16+8*i.val):Nat) by unfold distance;omega,prefix_sample _ _ (by omega),
    bits_field]

def decode (x : Row) (r : Int) (fuel : Nat) : Option (Table × State) :=
  let table := readMask x r
  (decodeWith (Mask.restore table) x r fuel).map fun u => (table,u)

theorem recover {fuel : Nat} (h : span m s+2≤fuel) :
    decode (install m s) ((compiler m).edge m s) fuel=some (m,s) := by
  rw [decode,mask]
  simp only [install,Compiler.decode _ _ _ (show span m s+(compiler m).padding≤fuel from h)]
  rfl

theorem injective {m n : Table} {s r : State} (h : install m s=install n r) :
    m=n ∧ s=r := by
  have e : (compiler m).edge m s=(compiler n).edge n r :=
    Edge.unique (x:=install n r) (by rw [← h];exact (compiler m).rightmost m s)
      ((compiler n).rightmost n r)
  have a := mask m s
  rw [h,e,mask] at a
  subst n
  exact ⟨rfl,Compiler.injective h⟩

theorem alignment :
    (compiler m).edge m s=251-64*first m s ∧ (stored m).edge m s=235-64*first m s := by
  unfold Compiler.edge Compiler.position Compiler.origin
  change 80+↑(16:Nat)-64*(first m s-↑(2:Nat))+27=_ ∧
      80+↑(0:Nat)-64*(first m s-↑(2:Nat))+27=_
  omega

def encoder := Compiler.encoding compiler parse
def warmEncoder := Compiler.encoding compiler fun w =>
  let p := parse w
  (p.1,Mask.prev p.1 p.2)

theorem prepare : encoder.row (input m s)=install m s := by
  rw [encoder,Compiler.encoded,parse_input]
  rfl

theorem readback :
    let w := input m s
    decode (encoder.row w) (encoder.start w+↑(encoder.data w).length-1)
      ((encoder.data w).length/64)=some (m,s) := by
  dsimp only
  rw [prepare]
  have h := (compiler m).extent m s
  have k : encoder.start (input m s)=Compiler.left m s := by simp [encoder,Compiler.encoding,parse_input]
  have l : encoder.data (input m s)=(compiler m).patch m s := by simp [encoder,Compiler.encoding,parse_input]
  rw [k,l,h.1]
  exact recover _ _ h.2

theorem simulates (n : Nat) :
    run (encoder.row (input m s)) (64*n)=install m (iterateSource (Mask.step m) s n) := by
  rw [prepare,install,Compiler.forever]
  rfl

theorem spatial :
    Halts (Mask.step m) done s ↔ both.eventually (encoder.row (input m s)) := by
  rw [prepare]
  exact (compiler m).halts m s

theorem prepare_warm : warmEncoder.row (input m s)=warm m s := by
  simp only [warmEncoder,Compiler.encoded,parse_input]
  rfl

theorem startup : run (warmEncoder.row (input m s)) 64=encoder.row (input m s) := by
  rw [prepare_warm,prepare,warm,install,Compiler.advance,Mask.step_prev]
  rfl

theorem temporal_halt :
    Halts (Mask.step m) done s ↔ ∃ t, Stored.receive (warmEncoder.row (input m s)) t=3 := by
  rw [prepare_warm,Stored.temporal_halt]
  simp only [receive_all,Stored.receive_all]

/-- The first two bits of each counter are observable before the next
launch. Even the sample times depend only on the table and phase. -/
theorem low_digits (n : Nat) :
    let u := iterateSource (Mask.step m) s n
    let x := run (encoder.row (input m s)) (64*n)
    let j := (compiler m).position m u-2
    x (j+3)=u.p ∧ frame x (Mask.delay m u.a) (j+2)=u.q ∧
    frame x (bDelay u.a) (j+1)=high u.b ∧ readC m u.a x j=high u.c := by
  rw [simulates]
  let u := iterateSource (Mask.step m) s n
  have h : Switch.Strip (install m u) ((compiler m).position m u-2) (code m u) :=
    (compiler m).full m u
  obtain ⟨p,q,b,c,_⟩ := command m u h
  exact ⟨p,q,b,c⟩

end Rule30.Double.Wide
