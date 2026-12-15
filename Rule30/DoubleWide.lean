import Rule30.DoubleEncoding
import Rule30.DoublePortWideRead
import Rule30.DoublePulseBranch
import Rule30.DoubleWideLead
import Rule30.DoubleWidePrefix

/-!
The thirty-ray controller on a full signed orbit. Its upper
twenty-eight rays still carry the original parity port. Two more
give the next digit of each register. We move the pulse prefix
sixteen ticks to retain the same detectors at the origin.
-/
namespace Rule30.Double.Wide
open Mask (Table span span_eq atTime first last tags value)
open Stored (distance)
open Rotor.Front.Pair.Compass Ruler

def panel : Panel where
  low := 2
  extra := 14
  phase := 4002
  short := by decide
  early := by decide
  word := code
  high := top
  lead m s := (lead m s).2
  lap m s := by rw [power_sweep]; exact code_period m s
  steps m s n := by rw [power_sweep]; exact code_steps m s n
  clean m s r := by rw [power_sweep]; exact clean m s r

variable (m : Table) (s : State)

def loaded (x n : Nat) (tag : Nat → Fin 4) := Pulse.program (Wide.prefix m x) n tag

theorem loaded_top (x n : Nat) (tag : Nat → Fin 4) :
    loaded m x n tag >>> (80+64*n+142)=power (80+64*n+142) x := by
  rw [loaded,Nat.shiftRight_add,Pulse.program_top,power_shift,prefix_top,
    ← power_plus,show 142+(80+64*n)=80+64*n+142 by omega]

theorem loaded_prefix {x n : Nat} {tag : Nat → Fin 4} {q r : Nat}
    (h : power (80+64*n+r) q=loaded m x n tag >>> (80+64*n+r)) :
    power r q=Wide.prefix m x >>> r := by
  rw [Nat.add_comm (80+64*n) r] at h
  exact Guard.Span.cut h (Eq.symm (Pulse.program_top ..))

theorem loaded_read (x n : Nat) (tag : Nat → Fin 4) {d q : Nat}
    (lt : d<80+64*n+142) (h : power d q=loaded m x n tag >>> d) :
    Guard.Match q (scheduled n tag d) := by
  by_cases l : d<80+64*n
  · exact Pulse.program_read (Wide.prefix m x) n tag l h
  obtain ⟨r,rfl⟩ : ∃ r, d=80+64*n+r := ⟨d-(80+64*n),by omega⟩
  have b := prefix_quiet m x (by show r<142;omega) (loaded_prefix m h)
  rw [scheduled,if_neg (by omega)]
  exact ⟨by rw [observe,if_neg b],iff_of_false b (by simp)⟩

def compiler : Compiler := ⟨panel,2,loaded m,loaded_top m,loaded_read m⟩
def install := (compiler m).install m s
def warm := install m (Mask.prev m s)

theorem prefix_sample {d : Nat} (l : d<142) :
    world ((compiler m).terminal m s) (-↑(distance m s+d:Nat)) 0=bits m d := by
  obtain ⟨q,h⟩ := world.strip ((compiler m).terminal m s) (-↑(distance m s+d:Nat)) 0
  exact (h 0).trans (prefix_bit m ((compiler m).start m s) l
    (loaded_prefix m (n:=span m s) (tag:=tags m s) (world.back h)))

theorem sample {d : Nat} (l : d<distance m s) :
    world ((compiler m).terminal m s) (-↑d) 0=Pulse.sample (span m s) (tags m s) d := by
  obtain ⟨q,h⟩ := world.strip ((compiler m).terminal m s) (-↑d) 0
  exact (h 0).trans (Pulse.program_bit (Wide.prefix m ((compiler m).start m s)) _ _ l
    (world.back h))

theorem early_sample (r : Nat) :
    world ((compiler m).terminal m s) (-↑((compiler m).gap m s+r:Nat)) 0=
      if r<30 then
        (power (4002-r) (code m (atTime m s ((compiler m).origin m s)))).testBit r
      else false := (compiler m).early_sample m s r

theorem past (d : Nat) :
    Pulse.decode (fun i => world ((compiler m).terminal m s) (-↑d-↑i) 0)=
      value m s (64*last m s-↑d) := by
  refine (compiler m).past_of m s (fun h => sample m s h) ?_ ?_ d
  · intro d a b
    let k := d-distance m s
    have g : (compiler m).gap m s=distance m s+142 := rfl
    apply prefix_decode m (d:=k) (by unfold k;omega)
    intro i hi
    rw [show -(d:Int)-↑i= -↑(distance m s+(k+i):Nat) by unfold k;omega,prefix_sample m s hi]
  exact decode_before m (atTime m s ((compiler m).origin m s))
    (fun k : Nat => world ((compiler m).terminal m s) (-↑((compiler m).gap m s+k:Nat)) 0)
    (early_sample m s)

theorem temporal (z : Int) :
    Pulse.decode (fun i => world ((compiler m).terminal m s) (z-64*last m s-↑i) 0)=
      value m s z := (compiler m).temporal_of m s (fun h => sample m s h) (past m s) z

theorem warm_at (t : Nat) :
    run (warm m s) t=world ((compiler m).terminal m s) (↑t-64-64*last m s) :=
  (compiler m).warm_at m s t

theorem receive_all (t : Nat) : Stored.receive (warm m s) t=value m s (↑t-56) := by
  rw [← temporal,Stored.receive]
  apply Pulse.decode_eq
  intro i h
  rw [warm_at,show (↑(t+(8-i):Nat):Int)-64-64*last m s=
    ↑t-56-64*last m s-↑i by omega]

theorem feedback (nz : s.tag≠0) : Pulse.Feedback (install m s) :=
  Pulse.feedback_of ((compiler m).now m s) nz
    (Pulse.prepared m s _ (fun _ l => sample m s l) nz)

end Rule30.Double.Wide
