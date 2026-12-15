import Rule30.QuickStopTripletLimitTable
import Rule30.QuickStopTripletClock

/-! Pass from the checked cover to the actual orbit on the infinite line. -/
namespace Rule30.Quick.Stop.Free.Port.Triplet.Limit

open Map

def Full (x : Row) := hit x=false ∧ x 12=false ∧ x 14=false
def Streak (x : Row) (n : Nat) := ∀ j<n,Full (run x (11*j))

variable {x : Row} {t n z : Nat}

theorem Full.packed (a : Full x) (h : Upper x n z) (l : 11≤n) : allowed n z := by
  have q := a.1
  rw [hit,Ten.gate h l] at q
  refine ⟨q,fun d => ?_,fun d => ?_⟩
  · exact (h 11 d).symm.trans a.2.1
  exact (h 13 d).symm.trans a.2.2

theorem admit (a : Armed x) (e : Full x) : (layer 0).has x := by
  obtain ⟨z,h,l⟩ := Upper.witness x 19
  have v : z%64=14 := (h.equal (d:=6) (by decide) (by decide)).symm.trans a.2
  obtain ⟨_,w,p⟩ := e.packed h (by decide)
  have y := w (by decide)
  have r := p (by decide)
  rw [Nat.testBit_to_div_mod,decide_eq_false_iff_not] at y r
  let i := z/64%32 + (z/4096%2)*32
  let j := z/16384
  have g : load i j=z := by unfold load i j;omega
  have b := start ⟨i,by unfold i;omega⟩ ⟨j,by unfold j;omega⟩
  dsimp only [Begin] at b
  rw [g] at b
  obtain ⟨u,d,q⟩ := b (e.packed h (by decide))
  exact ⟨⟨_,u⟩,Map.trim h d q⟩

theorem follow (a : Armed x) (e : Streak x 7) (l : t≤66) :
    (layer t).has (run x t) := by
  have q (j : Nat) (v : j<7) : trial x j=false := (e j v).1
  induction t with
  | zero => exact admit a (e 0 (by decide))
  | succ t ih =>
    obtain ⟨i,h⟩ := ih (by omega)
    obtain ⟨m,r,w⟩ := route ⟨t,l⟩ i
    dsimp only at m r w
    obtain ⟨u,p⟩ := extend h r
    have d := Ten.clock (a.visit (k:=t/11) (fun j f => q j (by omega)))
      (q _ (by omega)) (t:=t%11) (by omega)
    rw [←run_add,show 11*(t/11)+t%11=t by omega] at d
    have y := p.step
    rw [d] at y
    have g (s : (t+1)%11=0) : Full (run x (t+1)) := by
      have f := e ((t+1)/11) (by omega)
      rwa [show 11*((t+1)/11)=t+1 by omega] at f
    obtain ⟨k,v,b⟩ := w u (fun s => (g s).packed y m)
    exact ⟨⟨_,k⟩,Map.trim y v b⟩

theorem limit (a : Armed x) : ¬Streak x 7 := by
  intro e
  obtain ⟨i,_⟩ := follow a e (t:=66) (by decide)
  exact Nat.not_lt_zero i.val i.isLt

end Rule30.Quick.Stop.Free.Port.Triplet.Limit
