import Rule30.DoubleRead
import Rule30.DoublePulsePrefix

/-!
One self-describing encoding for every table and state. Sixteen
isolated pulses record the table before either register first reaches
zero. This copy is independent of the representation of C in the port.
It allows the decoder to recover the convention from the row alone.
-/
namespace Rule30.Double
open Mask

namespace Pulse
variable (m : Table)

def loaded (x n : Nat) (tag : Nat → Fin 4) := program (Pulse.prefix m x) n tag

theorem loaded_top (x n : Nat) (tag : Nat → Fin 4) :
    loaded m x n tag >>> (80+64*n+128)=power (80+64*n+128) x := by
  rw [loaded,Nat.shiftRight_add,program_top,power_shift,prefix_top,
    ← power_plus,show 128+(80+64*n)=80+64*n+128 by omega]

theorem loaded_prefix {x n : Nat} {tag : Nat → Fin 4} {q r : Nat}
    (h : power (80+64*n+r) q=loaded m x n tag >>> (80+64*n+r)) :
    power r q=Pulse.prefix m x >>> r := by
  rw [Nat.add_comm (80+64*n) r] at h
  exact Guard.Span.cut h (Eq.symm (program_top ..))

theorem loaded_read (x n : Nat) (tag : Nat → Fin 4) {d q : Nat}
    (lt : d<80+64*n+128) (h : power d q=loaded m x n tag >>> d) :
    Guard.Match q (scheduled n tag d) := by
  by_cases l : d<80+64*n
  · exact program_read (Pulse.prefix m x) n tag l h
  obtain ⟨r,rfl⟩ : ∃ r, d=80+64*n+r := ⟨d-(80+64*n),by omega⟩
  have b := prefix_quiet m x (by show r<128;omega) (loaded_prefix m h)
  rw [scheduled,if_neg (by omega)]
  exact ⟨by rw [observe,if_neg b],iff_of_false b (by simp)⟩

end Pulse

def stored (m : Table) : Compiler :=
  ⟨narrow,2,Pulse.loaded m,Pulse.loaded_top m,Pulse.loaded_read m⟩

def install (m : Table) (s : State) := (stored m).install m s

namespace Stored
variable (m : Table) (s : State)

/-- Tick distance from the final report to the end of the table. -/
def distance := 80+64*span m s

theorem prefix_sample {d : Nat} (l : d<128) :
    world ((stored m).terminal m s) (-↑(distance m s+d:Nat)) 0=Pulse.bits m d := by
  obtain ⟨q,h⟩ := world.strip ((stored m).terminal m s) (-↑(distance m s+d:Nat)) 0
  have e := world.back h
  exact (h 0).trans (Pulse.prefix_bit m ((stored m).start m s) l
    (Pulse.loaded_prefix m (n:=span m s) (tag:=tags m s) e))

/-- R is the absolute position of the rightmost one. Start four
commands before the first actual report. The recorded fields arrive
in descending order at site zero. -/
def readMask (x : Row) (r : Int) : Table := fun i =>
  run (recall x r (64*(firstDate r-2))) (176-8*i.val) 0

theorem mask :
    readMask (install m s) ((stored m).edge m s)=m := by
  funext i
  rw [readMask,install,Compiler.first_edge,Compiler.recover,Compiler.install_atTime,world.after]
  have a := span_eq m s
  have b : (stored m).origin m s=first m s-2 := rfl
  rw [b,show 64*(first m s-2-2)-64*last m s+↑(176-8*i.val:Nat)=
    -↑(distance m s+8*i.val:Nat) by unfold distance;omega,prefix_sample _ _ (by omega),
    Pulse.bits_field]

def decode (x : Row) (r : Int) (fuel : Nat) : Option (Table × State) :=
  let table := readMask x r
  (decodeWith (restore table) x r fuel).map fun u => (table,u)

theorem recover {fuel : Nat} (h : span m s+2≤fuel) :
    decode (install m s) ((stored m).edge m s) fuel=some (m,s) := by
  rw [decode,mask]
  simp only [install,Compiler.decode _ _ _ (show span m s+(stored m).padding≤fuel from h)]
  rfl

theorem injective {m n : Table} {s r : State} (h : install m s=install n r) :
    m=n ∧ s=r := by
  have e : (stored m).edge m s=(stored n).edge n r :=
    Edge.unique (x:=install n r) (by rw [← h];exact (stored m).rightmost m s)
      ((stored n).rightmost n r)
  have a := mask m s
  rw [h,e,mask] at a
  subst n
  exact ⟨rfl,Compiler.injective h⟩

end Stored
end Rule30.Double
