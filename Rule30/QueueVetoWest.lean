import Rule30.QueueVetoDouble
import Rule30.WatchHeadCanalRun

/-! Until the first double low, the entire half-line through b−7
stays on its original clock. Only the final cell changes at onset. -/
namespace Rule30.QueueVeto.Contact
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

variable {x : Row} {b : Int} {a t : Nat}

def West (x : Row) (b : Int) (p : Nat) (m : Nat) :=
  ∀ i≥m, x (b-↑(i:Nat))=ground p i

private theorem reference (b : Int) (a : Nat) : Lower (step (lay b a 0)) b (a+1) := by
  apply (lower _ _ _).next
  rw [hit,top];simp

theorem strict (h : West x b a 7) : West (step x) b (a+1) 8 := by
  intro i l
  rw [←reference b a i,step,step,
    show b-↑i-1=b-↑(i+1:Nat) by omega,show b-↑i+1=b-↑(i-1:Nat) by omega,
    h _ (by omega),h _ (by omega),h _ (by omega),lower,lower,lower]

private theorem rises (a : Nat) (e : ground a 7=false) : ground (a+1) 7=true := by
  have k : ∀ p : Fin 13, ground p.val 7=false → ground (p.val+1) 7=true := by decide +kernel
  have f := k ⟨a%13,by omega⟩
  simp only [ground,field,Nat.mod_mod,show (a%13+1)%13=(a+1)%13 by omega] at f
  exact f e

theorem further (h : West x b a 7)
    (r : ¬(x (b-7)=false ∧ step x (b-7)=false)) : West (step x) b (a+1) 7 := by
  intro i l
  by_cases g : 8≤i
  · exact strict h i g
  obtain rfl : i=7 := by omega
  cases f : ground a 7 with
  | false =>
    rw [rises a f]
    have v : ¬step x (b-↑(7:Nat))=false := fun k => r ⟨(h 7 (by decide)).trans f,k⟩
    cases k : step x (b-↑(7:Nat))
    · exact False.elim (v k)
    rfl
  | true =>
    rw [←reference b a 7,step,step,show b-↑(7:Nat)-1=b-↑(8:Nat) by omega,
      h 8 (by decide),h 7 (by decide),lower,lower,f]
    simp [localRule]

theorem preserved (h : Lower x b a) (g : ∀ i≤t, ¬two x b i) :
    West (run x t) b (a+t) 7 := by
  induction t with
  | zero => exact fun i _ => h i
  | succ t ih =>
    apply further (ih (fun i l => g i (by omega)))
    rintro ⟨f,d⟩
    exact g _ (Nat.le_refl _) ⟨by omega,by rwa [Nat.add_sub_cancel],d⟩

theorem synchronized (h : Lower x b a) (f : First x b t) :
    (a+(t+lagAt x b a t))%13=12 := by
  have m := (intact h f.2 t (by omega)).current.symm.trans f.1.1
  have z : clock ((a+t)%13)=false := by simpa only [clock,Nat.mod_mod] using m
  have k : ∀ p : Fin 13, clock p.val=false →
      p.val=0 ∨ p.val=3 ∨ p.val=5 ∨ p.val=10 ∨ p.val=11 := by decide
  unfold lagAt
  rw [←Nat.add_assoc,←Nat.mod_add_mod]
  have u := k ⟨(a+t)%13,by omega⟩ z
  dsimp only at u
  rcases u with l|l|l|l|l <;> rw [l,delay] <;> first | decide | split <;> decide

end Rule30.QueueVeto.Contact
