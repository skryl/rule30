import Rule30.CopperGuardChimeSeam

/-!
The first heartbeat loss is on one column. With the next column as
well there is another alarm in every sufficiently long later interval.
-/
namespace Rule30.Copper.GuardChime
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open ForwardLoom.Echo (reading western)
open Plan.Packed (pack pack_bit pack_lt)

def loss (x : Row) (t : Nat) := 11≤t ∧ reading x 0 t≠reading x 0 (t-11)
def breaks (x : Row) := ∃t, loss x t
def repeats (x : Row) := ∀v,∃t, v≤t ∧ loss x t

variable (p : Program)

def drift (a : Nat) := period p*a

theorem rest : ¬breaks (view p 0) := by
  rintro ⟨t,l,e⟩
  apply e
  rw [view,Clock.zero]
  obtain ⟨a,b⟩ := clean p
  apply Prod.ext
  · exact Classical.byContradiction fun h => silent p ⟨t,l,by rw [view,Clock.zero]; exact h⟩
  change run (stock p) t 1=run (stock p) (t-11) 1
  rw [(a.protected b _).1 1 (by decide),(a.protected b _).1 1 (by decide)]
  exact same (by omega)

theorem earliest {j : Nat} (l : 25≤j) (k : Nat) :
    let x := view p (2^j*(2*k+1))
    loss x (time p j) ∧ ∀u<time p j, ¬loss x u := by
  dsimp only
  have z := (first p l k).1
  refine ⟨⟨z.1,fun a => z.2 (congrArg Prod.fst a)⟩,?_⟩
  have g := shifted p 0 j k
  rw [Nat.zero_add] at g
  have eq (t : Nat) (u : t<time p j) :
      reading (view p (2^j*(2*k+1))) 0 t=reading (view p 0) 0 t := by
    have h := deep p l
    apply Prod.ext
    · exact (arriving p l g).1 _ u
    have a := (Ruler.front g t).2 (1-↑t) (by omega)
    simpa only [reading,frame,Int.sub_add_cancel,Int.zero_add] using a
  rintro u h ⟨a,b⟩
  rw [eq _ h,eq (u-11) (by omega)] at b
  exact rest p ⟨u,a,b⟩

theorem location (a t : Nat) :
    reading (view p a) 0 t=reading (stock p) (drift p a) (drift p a+t) := by
  have g : view p a=slide (run (stock p) (drift p a)) (drift p a) := rfl
  rw [g,reading,reading,slideRun,run_add]
  simp only [slide,Int.zero_add,Int.add_comm (1:Int)]

theorem further {a : Nat} (h : width≤drift p a) (v : Nat) :
    ∃t,v+11≤t ∧ t≤v+drift p a+width+21 ∧ loss (view p a) t := by
  let r := (10-(drift p a+v+10)%11)
  have u : r≤10 := by unfold r;omega
  have d : (drift p a+(v+r))%11=0 := by unfold r;omega
  obtain ⟨j,l,g⟩ := forced p d (drift p a) h
  refine ⟨v+r+j+11,by omega,by omega,by omega,?_⟩
  rw [location,location,Nat.add_sub_cancel]
  rw [show drift p a+(v+r+j+11)=drift p a+(v+r)+j+11 by omega,
      show drift p a+(v+r+j)=drift p a+(v+r)+j by omega]
  exact Ne.symm g

theorem permanent {a : Nat} (h : width≤drift p a) : repeats (view p a) := by
  intro v
  obtain ⟨t,l,_,g⟩ := further p h v
  exact ⟨t,by omega,g⟩

end Rule30.Copper.GuardChime
