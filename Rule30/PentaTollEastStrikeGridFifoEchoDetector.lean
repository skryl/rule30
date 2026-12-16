import Rule30.PentaTollEastStrikeGridFifoEchoWalk
import Rule30.Simulation

/-! Lift a local detector to arbitrarily late observations on a bounded
speed path. A single additional next-frame bit authenticates a stationary
read whenever the detected word forces a 100 in its next interior. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Echo.Walk
set_option Elab.async false
set_option maxHeartbeats 1650000
set_option maxRecDepth 660

def view (x : Row) (g t : Nat) : Row := fun i => run x t (i+↑(shift g t))
def Guard (d : Detector) (i : Int) := ∀y,d.fires y →
  Rule30.step y i=true ∧ Rule30.step y (i+1)=false ∧ Rule30.step y (i+2)=false

def heard (d : Detector) (i : Int) (g : Nat) (x : Row) (t : Nat) :=
  d.fires (view x g t) ∧ view x g (t+1) i=true

variable {x : Row} {d : Detector} {b i : Int} {g j p t : Nat}

theorem transport {r : Nat} (u : shift g (t+1)=shift g t+r) :
    view x g (t+1) i=Rule30.step (view x g t) (i+r) := by
  rw [view,run,u]
  unfold Rule30.step view
  have h : i+↑(shift g t+r:Nat)=i+↑r+↑(shift g t) := by omega
  rw [h,show i+↑r+↑(shift g t)-1=i+↑r-1+↑(shift g t) by omega,
    show i+↑r+↑(shift g t)+1=i+↑r+1+↑(shift g t) by omega]

theorem certify (a : Guard d i) (x : Row) (g t : Nat) :
    heard d i g x t ↔ paused g t ∧ d.fires (view x g t) := by
  constructor
  · rintro ⟨v,f⟩
    refine ⟨?_,v⟩
    by_cases l : paused g t
    · exact l
    rcases moving l with e|e
    · rw [transport e,show (↑(1:Nat):Int)=1 by decide,(a _ v).2.1] at f
      contradiction
    rw [transport e,show (↑(2:Nat):Int)=2 by decide,(a _ v).2.2] at f
    contradiction
  rintro ⟨l,v⟩
  refine ⟨v,?_⟩
  rw [transport (r:=0) (fixed l).2,Int.natCast_zero,Int.add_zero,(a _ v).1]

theorem carry (e : ∀k,b<k → x k=false) (l : b+↑p-i<↑j) :
    run x (2^j+p) (i+↑(2^j:Nat))=run x p i := by
  have a := Cascade.prefix_period x b e j p (b+↑p-i) l
  rwa [Cascade.frame,Cascade.frame,show b+↑(p+2^j:Nat)-(b+↑p-i)=i+↑(2^j:Nat) by omega,
    show b+↑p-(b+↑p-i)=i by omega,Nat.add_comm p] at a

theorem copy (e : ∀k,b<k → x k=false) (s : b-d.start≤g) (l : g+p<j) :
    d.fires (view x g (2^j+p)) ↔ d.fires (run x p) := by
  have h : ∀n : Nat,view x g (2^j+p) (d.start+↑n)=run x p (d.start+↑n) := by
    intro n
    rw [view,(park g p j l).2.2]
    exact carry e (by omega)
  simp only [Detector.fires,h]

theorem character (e : ∀k,b<k → x k=false) (s : b-d.start≤g) (a : Guard d i) (t : Nat) :
    heard d i g x t ↔ ∃p j,d.fires (run x p) ∧ g+p<j ∧ t=2^j+p := by
  rw [certify a]
  constructor
  · rintro ⟨l,f⟩
    obtain ⟨u,w⟩ := exact l
    refine ⟨offset t,t.log2,?_,u,w⟩
    apply (copy e s u).mp
    rwa [←w]
  rintro ⟨p,j,h,u,rfl⟩
  exact ⟨(park g p j u).1,(copy e s u).mpr h⟩

theorem listen (e : ∀k,b<k → x k=false) (s : b-d.start≤g) (a : Guard d i) (cut : Nat) :
    d.eventually x ↔ ∃t,cut≤t ∧ heard d i g x t := by
  constructor
  · rintro ⟨p,f⟩
    let j := g+p+cut+1
    refine ⟨2^j+p,?_,(character e s a _).mpr ⟨p,j,f,by unfold j;omega,rfl⟩⟩
    have := Nat.lt_two_pow_self (n:=j)
    unfold j at *
    omega
  rintro ⟨t,_,h⟩
  obtain ⟨p,_,u,_⟩ := (character e s a t).mp h
  exact ⟨p,u⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Echo.Walk
