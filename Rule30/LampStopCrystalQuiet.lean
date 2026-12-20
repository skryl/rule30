import Rule30.LampStopCrystalBreak
import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalEternal

/-!
Every complete four-pulse group keeps the receiver idle for
48 more ticks. An unbounded pulse stream silences it forever.
A finite ending trips it infinitely often, in every phase.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Crystal.Watch
open Fifteen Branch Pick Short Twin Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Rule30.Grid.Revisit.Visit
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (Shows trit)
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet
open Three (western)
variable {x y : Row} {n i k j t m : Nat} {b : Bool} {r a : Int}

theorem hold (e : 2≤n) (h : Shows y n (stack (4*k)).reverse)
    (d : drop (Three.western y) n=load stock) :
    drop (Three.western (frame y (48*k))) (n+717)=Repeat.unscan lead.reverse stock := by
  let m := 96*k
  have v := Lane.view y m
  have f := (v.history e (u:=(stack (4*k)).reverse) (by
    rw [List.length_reverse,stack,train_size];unfold m;omega)).mpr h
  have w := (v.tail (w:=n) (by omega)).trans d
  have u := preTape (j:=k) (by omega) f w
  rw [Future,List.length_reverse,List.reverse_reverse,train_len,show layer.reverse.length=48 by rfl,
    List.length_nil,Nat.add_zero] at u
  have c (j : Nat) : fillTrace (Twin.train layer.reverse [] j)
      (Repeat.unscan lead.reverse stock)=Repeat.unscan lead.reverse stock := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Twin.train,fill_append,ih,preclock]
  rw [←(v.advance _).tail (by unfold m;omega),←Nat.add_assoc,Repeat.before,u,preloaded w,c]

theorem still (e : 2≤n) (h : ∀k,k≤i → Shows y n (stack (4*k)).reverse)
    (d : drop (Three.western y) n=load stock) (l : a+↑n≤ -765) (g : t<48*i) :
    ¬Fires (Rule30.run y t) a := by
  let k := t/48
  let m := t%48
  have u := hold e (h k (by unfold k;omega)) d
  have v := hold e (h (k+1) (by unfold k;omega)) d
  have base (r : Int) (p : r≤a+1) :
      frame (Rule30.run y t) 48 r=Rule30.run y t r := by
    have z : frame y (t+48) (r-↑t)=frame y t (r-↑t) := by
      generalize q : r-↑t=j
      rw [show t+48=48*(k+1)+m by unfold k m;omega,
        show t=48*k+m by unfold k m;omega,Ruler.add,Ruler.add]
      apply Lane.Echo.Post.shield (w:=n+717) _ _ (by unfold m;omega)
      intro j lj
      have f := congrFun (v.trans u.symm) ((-j).toNat-(n+717))
      rw [drop,drop,Three.western,Three.western,
        show -↑(n+717+((-j).toNat-(n+717)):Nat)=j by omega] at f
      exact f
    rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,show r-↑t+↑(t+48:Nat)=r+↑(48:Nat) by omega,
      Rule30.run_add] at z
    exact z
  rw [Fires,base _ (by omega),base _ (by omega)]
  simp

theorem quiet (h : Dormant y n) (a : Int) (l : a+↑n≤ -765) (t : Nat) :
    ¬Fires (Rule30.run y t) a :=
  still (i:=t+1) h.1 (fun _ _=>h.2.1 _) h.2.2 l (by omega)

theorem before (h : Armed y n i b) (a : Int) (l : a+↑n≤ -765) (g : t<48*i) :
    ¬Fires (Rule30.run y t) a := by
  refine still h.1 (fun k q=>?_) h.2.2 l g
  have f := take h.2.1
  rw [show 4*i+b.toNat=4*i+b.toNat-4*k+4*k by omega,stack,append_train,List.reverse_append] at f
  exact take f

theorem exact (h : Armed y n i b ∨ Dormant y n) (l : a+↑n≤ -765) :
    (∃t,Fires (Rule30.run y t) a) ↔ Armed y n i b := by
  constructor
  · rintro ⟨t,e⟩
    exact h.resolve_right (fun z=>quiet z a l t e)
  intro d
  obtain ⟨t,_,e⟩ := often d a 0
  exact ⟨t,e⟩

end Field.Crystal.Watch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
