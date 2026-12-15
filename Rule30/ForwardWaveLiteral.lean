import Rule30.ForwardWaveRecord

/-!
At any receiving ray the physical cell reads the pulse parity and Rule 30
writes its complement. On odd distances the write is one tick later.
-/
namespace Rule30.ForwardWave
open Rotor.Front.Pair.Compass
open Queue (launch)
open CTS (Program)
open Pulse (Word)
open ForwardBounce (AtLevel)
open Queue (code panel)
open Ruler (frame)

variable {p : Program} {w : Word} {s i j k n : Nat}

def write (x : Row) (b i : Nat) :=
  frame x (b+(i+1)/2) (-2-↑i)

theorem literal (p : Program) (h : launch 0 w+s=2^j*n) :
    flags p w s (station p j)=decide (n%2=1) ∧
    write ((code p).row w) (period p*s) (station p j)=(!decide (n%2=1)) := by
  have z := ((panel p).reset _ j).mpr (Nat.dvd_mul_right (2^j) n)
  obtain ⟨u,v⟩ := ((panel p).blank ..).mp z
  obtain ⟨a,b,_⟩ := (panel p).geometry j
  have c : HeadContact.Clear ((panel p).stream (2^j*n)) (-2) (station p j) := by
    change HeadContact.Clear _ (panel p).source ((panel p).distance j)
    rw [HeadContact.Clear,b]
    exact v
  rw [flags,strip,write,Ruler.add,emitted,h]
  change _ ∧ HeadContact.write _ (-2) _=_
  rw [c.read u a,c.complement u a]
  change (panel p).stream _ ((panel p).source-↑((panel p).distance j))=_ ∧
    (!(panel p).stream _ ((panel p).source-↑((panel p).distance j)))=_
  rw [b,(panel p).active]
  exact ⟨rfl,rfl⟩

/-- Presence of an incoming enable at a tap characterizes its arrival slots. -/
theorem heard : enabled (flags p w s) (first p) (station p j)=true ↔
    2^j ∣ launch 0 w+s := by
  rw [enabled_iff,←arrives (p:=p)]
  exact ⟨And.right,fun e => ⟨reaches p j,e⟩⟩

theorem raw (p : Program) (h : launch 0 w+s=2^j*n) :
    run ((code p).row w) (tick (period p*s) (station p j))
      (site (period p*s) (station p j))=decide (n%2=station p j%2) := by
  have u := (literal p h).1
  rw [flags,original] at u
  split at u <;>
    cases t : run ((code p).row w) (tick (period p*s) (station p j))
      (site (period p*s) (station p j)) <;>
    simp [t] at u ⊢ <;> omega

end Rule30.ForwardWave
