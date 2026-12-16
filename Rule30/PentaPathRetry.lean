import Rule30.PentaPathCapture

namespace Rule30.Penta.Path
open HiddenTile.Ivy.Fifo (Word line)
open Observer (headDate headSite opened)
open DoubleRelay.Bobbin.Track
open Rotor.Front.Pair.Compass.Queue
open TrackOrigin (board)
open Ruler (frame)
set_option Elab.async false
variable {d n i j m t k r : Nat} {c p : CTS.Program} {w : Word}

/-- The chosen photo is on the original rank, at a strictly later return
of its carrier. -/
theorem repeats (c p : CTS.Program) (w : Word) (n : Nat) :
    ∃k>0, capture c p w n=headDate c p w n+quantum c w n*(2*k) := by
  obtain ⟨h,e⟩ := slots c p w n (choice c p w n)
  have a := after c p w n (choice c p w n)
  rw [e,emission] at a
  have l := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_succ_lt_succ a)
  have m : (choice c p w n).toNat=slot p w n%2 := by
    rw [leak,raw]
    by_cases z : slot p w n%2=1
    · rw [decide_eq_true z,z];rfl
    rw [decide_eq_false z]
    change 0=_
    omega
  have t : ∃k>0,2*h+(choice c p w n).toNat=slot p w n+2*k :=
    ⟨h-slot p w n/2,by omega,by omega⟩
  obtain ⟨k,pos,u⟩ := t
  refine ⟨k,pos,?_⟩
  rw [capture,e,u,Nat.mul_add,emission]
  omega

theorem sameRay (c p : CTS.Program) (w : Word) (n : Nat) :
    site (capture c p w n)-↑(capture c p w n)+↑(threshold c p w)=
      headSite c p w n-↑(headDate c p w n) := by
  obtain ⟨_,a,b⟩ := inside c p w n (choice c p w n)
  rw [capture,site,focus (Nat.le_of_lt a) b,headSite,←rank,located,level]
  omega

def aligned (c : CTS.Program) (w : Word) (n : Nat) (t : Nat) :=
  Ruler.frame (Observer.row c w) t (-↑(depth c w n))

/-- No common list of aligned carrier reads sees anything about the
payload. This even permits looking at the canonical tap of each seed. -/
theorem payloadIndependent {c' : CTS.Program} {v : Word} (e : width c w=width c' v)
    (n k : Nat) :
    aligned c w n (quantum c w n*k+1) =
      aligned c' v n (quantum c w n*k+1) := by
  have f : quantum c w n=quantum c' v n := by rw [quantum,exponent,e];rfl
  rw [aligned,aligned,carrier,f,carrier]

theorem anyCarrier (c : CTS.Program) (w : Word) :
    (fun n k => aligned c w n (quantum c w n*k+1)) =
      (fun (_ k : Nat) => decide (k%2=1)) := by
  funext n k
  exact carrier ..

theorem bothTraces (c p : CTS.Program) (w : Word) :
    (fun n b => trace (seed c p w) (photo c p w n b)) =
      (fun (_ : Nat) (b : Bool) => b) := by
  funext n b
  exact both ..

end Rule30.Penta.Path
