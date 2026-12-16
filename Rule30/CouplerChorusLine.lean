import Rule30.CouplerChorusDrift

/-! Transfer all the aligned opportunities to one laboratory
column. The windows certify pulses on the same unedited run.
A detector that simply counts subsequent 010s need not know
the windows. Additional 010s between trials are allowed. -/
namespace Rule30.Coupler.Chorus
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit
open Queue (launch)
open Queue.Fast (Clock raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Surge (mark scale rank)
open Current (clock line pin time stamp span epoch station hops Hear Report range)
open QueueVeto.FuseLine (relay)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false

variable {x : Row} {s : Int} {t b : Nat}

theorem raised (p : pulse (run x b) s t) : pulse x s (b+t) := by
  have v := p.1
  rw [pulse,←run_add,←run_add,←run_add,show b+(t-2)=b+t-2 by omega,
    show b+(t-1)=b+t-1 by omega] at p
  exact ⟨by omega,p.2⟩

variable {P u : Word} {j n i : Nat}

structure Tone (P u : Word) (j n i : Nat) : Prop where
  first : First (raw P u j n i) (station P u j n) (26*target P j i)
  heard : ∀a,a+13≤26*target P j i → Hear (run (raw P u j n i) a) (station P u j n)
  pulseAt : pulse ((Current.encode P).row u) (station P u j n) (arrive P u j n i)
  next : arrive P u j n i<start P u j n (i+1)

def Train (P u : Word) (j n K : Nat) :=
  ∀i,i≤K → Tone P u j n i

theorem broadcast (h : 67≤j)
    (e : 2^(rank j+(80+39*shift P j i)+1)∣epoch u+stamp P u j (pick P j n i)) :
    Tone P u j n i := by
  have v := Current.range P u _ _ _ e
  have z := Current.geometry _ (Current.enough (P:=P) h)
  have r := fromRange (Current.pinLow ..) v
    (by unfold target;omega : 39*target P j i≤span P j+(80+39*shift P j i))
    (by unfold target;omega)
  rw [←stationary] at r
  refine ⟨r.1,r.2,?_,separate _ _ _ _ _ h⟩
  rw [Current.installed,arrive]
  exact raised r.1.1

theorem wide (f : Fires P u j false) (h : 67≤j) (N K : Nat) :
    ∃n,N≤n ∧ n<N+2^depth (stride P j) K ∧ Train P u j n K := by
  obtain ⟨m,v⟩ := Current.date f
  obtain ⟨n,r,q,e⟩ := choose (stride P j) m N K
  refine ⟨n,r,q,fun i l => broadcast h ?_⟩
  have g : 2^depth (stride P j) i∣m+pick P j n i := e i l
  rw [v,Surge.bias,if_neg (by decide),Nat.add_zero]
  rw [show rank j+(80+39*shift P j i)+1=3*j+3+depth (stride P j) i by
    unfold rank shift depth;omega,Nat.pow_add _ (3*j+3)]
  exact Nat.mul_dvd_mul_left _ g

theorem head {K : Nat} (h : 67≤j) (r : Train P u j n K) : Report P u j n := by
  have z := r 0 (Nat.zero_le _)
  have w := Current.geometry _ (Current.enough (P:=P) h)
  have u₀ : target P j 0=hops (span P j) := by simp [target,shift,delay,stepCount]
  have u₁ : raw P u j n 0=line P u j n := by rw [raw,pick,first]
  obtain ⟨q,v,_⟩ := z
  rw [u₀,u₁] at q v
  exact ⟨q,fun _ l => v _ (by omega)⟩

end Rule30.Coupler.Chorus
