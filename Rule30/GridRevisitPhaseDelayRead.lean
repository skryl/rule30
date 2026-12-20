import Rule30.GridRevisitPhaseDelayProbe

/-!
Address k selects literal k and the unary instruction attached
to it. The same table can be probed at any address by changing
one cell of the quiescent launch row. When the stored enable there
is low neither fixed marker occurs, for all time.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Dynamic
open HiddenFollow
open HiddenFollow.Phase
open HiddenTile.Relay (put)
open Unary (Program)
open Scan (Mark)
open Pair (Bits Initial)

def data (d : Bits) : Bits := fun i => if i%10=5 then d (i/10) else false
def control (u : Program) : Program := fun i => if i%10=5 then u (i/10) else .hold
def memory (d : Bits) (u : Program) := Jump.table (data d) (control u)
def request (k : Nat) := 50328+99660*k
def select (g d : Bits) (u : Program) (k : Nat) :=
  put (board (fun _ => false) g (memory d u)) (pin k) true

variable {f g : Bits} {k : Nat}

theorem stored (d : Bits) (u : Program) (k : Nat) :
    data d (address k)=d k ∧ control u (address k)=u k := by
  rw [data,control,address,if_pos (by omega),if_pos (by omega),
    show (5+10*k)/10=k by omega]
  exact ⟨rfl,rfl⟩

theorem date (k : Nat) : 2+request k=time (address k) := by
  unfold request time address
  omega

theorem reply (h : Initial f g k) (d : Bits) (u : Program) :
    let x := board f g (memory d u)
    let t := request k
    (∀i,i<t → ∀e,¬Mark (run x i) (-175) e) ∧
    (∀e,Mark (run x t) (-175) e ↔ e=d k) ∧
    (∀n,run x (t+74840*n) (-175-24820*↑n)=d (k+n) ∧
      run x (t+74840*n+3742) (-1416-24820*↑n)=(u (k+n)).apply (d (k+n))) ∧
    ∀c,run (put (run x t) (-175) c) 3742 (-1416)=(u k).apply c := by
  obtain ⟨p,q,s,r⟩ := lookup h (data d) (control u)
  dsimp only [board,memory]
  rw [(stored d u k).1] at q
  rw [(stored d u k).2] at r
  refine ⟨?_,?_,?_,?_⟩
  · intro i l e
    rw [←run_add]
    exact p _ (by rw [←date];omega) e
  · rw [←run_add,date]
    exact q
  · intro n
    have e := s (10*n)
    rw [show address k+10*n=address (k+n) by unfold address;omega,
      (stored d u (k+n)).1,(stored d u (k+n)).2,show 7484*(10*n)=74840*n by omega,
      show 2482*↑(10*n:Nat)=(24820:Int)*↑n by omega] at e
    simp only [←run_add,←Nat.add_assoc,date]
    exact e
  rw [←run_add,date]
  exact r

theorem enabled (g d : Bits) (u : Program) (k : Nat) : Query.Signal (select g d u k) ↔ g k=true := by
  rw [select,edit,decision]
  simp [Pair.replace]

theorem fetch (h : g k=true) (d : Bits) (u : Program) :
    let x := select g d u k
    let t := request k
    (∀i,i<t → ∀e,¬Mark (run x i) (-175) e) ∧
    (∀e,Mark (run x t) (-175) e ↔ e=d k) ∧
    run x t (-175)=d k ∧ run x (t+3742) (-1416)=(u k).apply (d k) := by
  have e : Initial (Pair.replace (fun _ => false) k true) g k := by
    constructor
    · simp [Pair.replace,h]
    intro i l
    simp [Pair.replace,show i≠k by omega]
  rw [select,edit]
  obtain ⟨a,b,c,_⟩ := reply e d u
  exact ⟨a,b,c 0⟩

end Rule30.Grid.Revisit.PhaseCounter.Delay.Dynamic
