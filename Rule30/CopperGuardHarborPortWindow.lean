import Rule30.CopperGuardHarborPortGate

/-! The first internal deviation has a self-authenticating
five-tick word at site 47. No phase counter is used by the test.
The first sample at site 48 starts low, ensuring enough history
even on a first-pass deviation. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}

open Quick.Decade (row round)
namespace Port
variable {y : Row} {v k i : Nat}


def trial (x : Row) (k : Nat) := run x (20*k)
def Passes (x : Row) (k : Nat) := ∀j<k,hold (trial x j)
def Fault (x : Row) (k : Nat) := Passes x k ∧ ¬hold (trial x k)
def date (x : Row) (k : Nat) := 20*k+lag (data (trial x k))

def flag (a b c d e : Bool) :=
  (a && b && c && !d && !e) || (a && !b && c && !d && e) || (!a && b && !c && !d && !e)

def mark (x : Row) (t : Nat) := 4≤t ∧
  flag (run x (t-4) 47) (run x (t-3) 47) (run x (t-2) 47)
    (run x (t-1) 47) (run x t 47)=true
def first (x : Row) (t : Nat) := mark x t ∧ ∀j<t,¬mark x j
def Quiet (x : Row) := ∀t,¬mark x t

theorem guidePhase (t : Nat) : guide (20*k+t)=guide t := by
  rw [guide,guide,show (20*k+t)%20=t%20 by omega]

theorem Passes.restored (p : Passes x k) (h : Ready x) : Ready (trial x k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have q := ih (fun j l => p j (by omega))
    rw [trial,Nat.mul_succ,run_add]
    exact q.back (p k (by omega))

theorem Passes.read (p : Passes x k) (h : Ready x) (u : t<20*k) :
    run x t 47=guide t := by
  obtain ⟨j,i,l,w⟩ : ∃j i,i<20 ∧ t=20*j+i := ⟨t/20,t%20,by omega,by omega⟩
  have y := p j (by omega)
  have q : Passes x j := fun s m => p _ (by omega)
  have b := q.restored h
  unfold hold at y
  rw [w,run_add,guidePhase]
  exact (b.before (t:=i) (by omega) (by omega) i (by omega)).read (by omega)

theorem Fault.event (p : Fault x k) (h : Ready x) :
    (∀j<date x k,run x j 47=guide j) ∧ run x (date x k) 47≠guide (date x k) := by
  have v := p.1.restored h
  have s := p.2
  have q := ranges (data (trial x k))
  unfold hold at s
  constructor
  · intro j l
    by_cases y : j<20*k
    · exact p.1.read h y
    unfold date at l
    rw [show j=20*k+(j-20*k) by omega,run_add,guidePhase]
    exact (v.before (t:=j-20*k) (by omega) (by omega) _ (by omega)).read (by omega)
  rw [date,run_add,guidePhase]
  exact v.lose s

def window (t : Nat) (v : Bool) := flag (guide (t-4)) (guide (t-3)) (guide (t-2)) (guide (t-1)) v

private theorem table : ∀i : Fin 20,
    let t := i.val+4
    window t (guide t)=false ∧
    (t%20 ∈ [1,5,7,8] → window t (!guide t)=true) := by decide +kernel

theorem certify (l : 4≤t) :
    window t (guide t)=false ∧
    (t%20 ∈ [1,5,7,8] → window t (!guide t)=true) := by
  have u := table ⟨(t-4)%20,by omega⟩
  dsimp only [window,guide] at u ⊢
  rw [show ((t-4)%20+4)%20=t%20 by omega,
    show ((t-4)%20+4-1)%20=(t-1)%20 by omega,
    show ((t-4)%20+4-2)%20=(t-2)%20 by omega,
    show ((t-4)%20+4-3)%20=(t-3)%20 by omega,
    show ((t-4)%20+4-4)%20=(t-4)%20 by omega] at u
  exact u

theorem absent (r : ∀i≤t,run x i 47=guide i) : ¬mark x t := by
  rintro ⟨l,e⟩
  rw [r _ (by omega),r _ (by omega),r _ (by omega),r _ (by omega),r _ (by omega)] at e
  exact Bool.noConfusion (e.symm.trans (certify l).1)

theorem Fault.range (p : Fault x k) (e : x 48=false) :
    4≤date x k ∧ date x k%20 ∈ [1,5,7,8] := by
  have v := p.2
  unfold hold at v
  have m : k=0 → lag (data (trial x k))≠1 := by
    rintro rfl
    have s : (data x).testBit 0=false := by
      rwa [data,word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero]
    exact (show ∀u : Fin 64,u.val.testBit 0=false → lag u.val≠1 by decide +kernel)
      ⟨data x,short _ 48 6⟩ s
  have w := ranges (data (trial x k))
  simp only [date,List.mem_cons,List.not_mem_nil]
  omega

theorem Fault.first (p : Fault x k) (h : Ready x) (e : x 48=false) :
    first x (date x k) := by
  obtain ⟨l,b⟩ := p.range e
  obtain ⟨m,u⟩ := p.event h
  refine ⟨⟨l,?_⟩,fun _ r => absent (fun i v => m i (by omega))⟩
  rw [m _ (by omega),m _ (by omega),m _ (by omega),m _ (by omega)]
  have y : run x (date x k) 47=(!guide (date x k)) :=
    (show ∀a b : Bool,a≠b → a=(!b) by decide) _ _ u
  rw [y]
  exact (certify l).2 b


end Port

end Rule30.Copper.GuardHarbor
