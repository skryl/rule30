import Rule30.GridRevisitPhaseDelayRequest

/-!
In a family with N+1 choices, the request and answer locations
can both be stationary. The sole input during the diagnostic
experiment is the time of one high assignment at the request
location. The same installed board serves every choice.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Dynamic.Fixed
open HiddenFollow
open HiddenFollow.Phase
open HiddenTile.Relay (put)
open Unary (Program)
open Pair (Bits)
open Scan (Mark)

def input (N : Nat) : Int := 16370+967980*↑N
def tick (i : Nat) := 967980*i
def place (N i : Nat) := 34*N+5*i
def enable (N : Nat) (g : Bits) : Bits := fun k =>
  if k≤34*N ∧ k%34=0 then g (N-k/34) else false
def entry (N : Nat) (d : Bits) : Bits := fun k =>
  if 34*N≤k ∧ k≤39*N ∧ k%5=34*N%5 then d ((k-34*N)/5) else false
def code (N : Nat) (u : Program) : Program := fun k =>
  if 34*N≤k ∧ k≤39*N ∧ k%5=34*N%5 then u ((k-34*N)/5) else .hold
def base (N : Nat) (g d : Bits) (u : Program) :=
  board empty (enable N g) (memory (entry N d) (code N u))
def ask (N : Nat) (g d : Bits) (u : Program) (i : Nat) :=
  put (run (base N g d u) (tick i)) (input N) true
def pause (N i : Nat) := request (place N i)-tick i

variable {N i : Nat} {g : Bits}

theorem same_pin (l : i≤N) :
    pin (34*(N-i))+↑(waitFor (39*i))=input N := by
  rw [pin,Pair.location]
  unfold waitFor input
  omega

theorem aligned (l : i≤N) (g d : Bits) (u : Program) :
    ask N g d u i=issue (enable N g) (memory (entry N d) (code N u)) (34*(N-i)) (39*i) := by
  rw [ask,base,issue,same_pin l,show waitFor (39*i)=tick i by unfold waitFor tick;omega]

theorem timing (l : i≤N) : tick i+pause N i=request (place N i) ∧
    pause N i=latency (34*(N-i)) (39*i) := by
  unfold tick pause place latency request tick
  omega

theorem select (l : i≤N) (g : Bits) : enable N g (34*(N-i))=g i := by
  rw [enable,if_pos (by omega),show N-34*(N-i)/34=i by omega]

theorem before (N : Nat) (g d : Bits) (u : Program) : ¬Query.Signal (base N g d u) := by
  rw [base,decision]
  simp [empty]

theorem low (l : i≤N) (g0 : g i=false) (d : Bits) (u : Program) :
    ¬Query.Signal (ask N g d u i) := by
  rw [aligned l]
  exact absent ((select l g).trans g0) _ _

theorem high (l : i≤N) (g1 : g i=true) (d : Bits) (u : Program) :
    let x := ask N g d u i
    let t := pause N i
    (∀j,j<t → ∀e,¬Mark (run x j) (-175) e) ∧
    (∀e,Mark (run x t) (-175) e ↔ e=d i) ∧
    run x t (-175)=d i ∧ run x (t+3742) (-1416)=(u i).apply (d i) := by
  obtain ⟨p,q,r⟩ := late ((select l g).trans g1) (entry N d) (code N u) (39*i)
  have b := r 0
  have y : entry N d (34*(N-i)+39*i)=d i := by
    rw [entry,if_pos (by omega),show (34*(N-i)+39*i-34*N)/5=i by omega]
  have e : code N u (34*(N-i)+39*i)=u i := by
    rw [code,if_pos (by omega),show (34*(N-i)+39*i-34*N)/5=i by omega]
  rw [y] at q
  simp only [Nat.add_zero,y,e] at b
  rw [aligned l,(timing l).2]
  exact ⟨p,q,b⟩

end Rule30.Grid.Revisit.PhaseCounter.Delay.Dynamic.Fixed
