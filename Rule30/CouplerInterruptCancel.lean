import Rule30.CouplerInterruptReference
import Rule30.CouplerInterruptPairTable

/-! Swapping the two trigger sites. Sixteen steps leave one common
defect within the first three links, regardless of the unused supply. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Interrupt
open Ancestry Plan.Packed

def reversed (x : Row) (d : Int) := change (change x d 105) d 106

variable {x : Row} {d : Int}

private theorem near (x : Row) (d : Int) (t : Nat) (u : t≤16)
    (i : Int) (a : i≤d+41) : run (reversed x d) t i=run x t i := by
  refine light_cone (fun j _ v => ?_)
  rw [reversed,change,if_neg (by omega),change,if_neg (by omega)]

theorem Two.pending (h : Two x d) :
    trace (reversed x d) d 0 16 ∧ Lower (run (reversed x d) 16) (d+41) 2 := by
  have m : Lower (reversed x d) d 0 := by
    intro i
    exact (near x d 0 (by decide) (d-(i:Int)) (by omega)).trans (h.next.lower i)
  have f : Quiet (reversed x d) d 16 := by
    intro i hi
    rw [hit,near x d i (by omega) _ (by omega),near x d i (by omega) _ (by omega)]
    simpa [hit] using h.waiting 0 i (by omega)
  refine ⟨⟨fun i e => ⟨wall m (fun j v => f j (by omega)),f i e⟩,wall m f⟩,?_⟩
  have r := h.next.1.west.west
  rw [show d+123-41-41=d+41 by omega] at r
  intro i
  rw [near x d 16 (by decide) _ (by omega)]
  exact r i

def defect : Nat := 0xf09a96d988bc335fec5294e19e25b97b9a381e908475a6117ce74a

private theorem recombine : ∀ w∈fork2.words,
    evolve (join 1 16 0x79fc (toggled (toggled w 105) 106)) 16%2^122 =
    defect%2^122 := by decide +kernel

private theorem toggleAt {n w j : Nat} (f : Has x (d+1) n w) (a : 1≤j) :
    Has (change x d j) (d+1) n (toggled w j) := by
  intro i hi
  rw [toggled,Nat.testBit_xor,Nat.testBit_two_pow,f i hi,change]
  by_cases u : j-1=i
  · rw [decide_eq_true u,if_pos (by omega)]
    simp
  rw [decide_eq_false u,if_neg (by omega)]
  simp

theorem Two.defect (h : Two x d) :
    Has (run (reversed x d) 16) (d+1) 216 Interrupt.defect := by
  obtain ⟨w,u,g⟩ := h.fork
  change Has x (d+1) 143 w at g
  have a := toggleAt (j:=106) (toggleAt (j:=105) g (by decide)) (by decide)
  have m : Lower (reversed x d) d 0 := (h.pending.1.1 0 (by decide)).1
  have b : Has (reversed x d) (d-15) 16 0x79fc := by
    intro i hi
    rw [show d-15+↑i=d-↑(15-i:Nat) by omega,m]
    have s : ∀ j : Fin 16, (0x79fc:Nat).testBit j.val=ground 0 (15-j.val) := by decide
    exact s ⟨i,hi⟩
  rw [show d+1=d-15+↑(16:Nat) by omega] at a
  have y := (b.append a).after (m:=122) 16 (by decide)
  rw [show d-15+↑(16:Nat)=d+1 by omega] at y
  intro i hi
  by_cases e : i<122
  · have k := congrArg (fun n => Nat.testBit n i) (recombine w u)
    dsimp only at k
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
      decide_eq_true e,Bool.true_and,Bool.true_and] at k
    exact k.symm.trans (y _ e)
  obtain ⟨z,hz,q⟩ := h.next.endpoint
  have p : ∀ k∈(layer 0).words, ∀ j : Fin 94, k.testBit (122+j.val)=
      Interrupt.defect.testBit (122+j.val) := by decide +kernel
  obtain ⟨j,rfl⟩ : ∃ j, i=122+j := ⟨i-122,by omega⟩
  rw [←show z.testBit (122+j)=Interrupt.defect.testBit (122+j) from p z hz ⟨j,by omega⟩,
    q _ (show 122+j<216 by omega)]
  symm
  apply light_cone
  intro k e _
  rw [reversed,change,if_neg (by omega),change,if_neg (by omega)]

theorem Two.cancel (h : Two x d) :
    Off (reversed x d) d ∧ Locked (run (reversed x d) 385) (d+41) 371 := by
  have s : reversedStart.holds (run (reversed x d) 16) (d+41) := by
    refine ⟨60,by decide,?_⟩
    intro i hi
    change i<175 at hi
    have b : ∀ j : Fin 175, (reversedStart.val 60).testBit j.val=
       Interrupt.defect.testBit (41+j.val) := by decide +kernel
    rw [show d+41+1+↑i=d+1+↑(41+i:Nat) by omega]
    exact (b ⟨i,hi⟩).trans (h.defect _ (by omega))
  obtain ⟨a,b⟩ := h.pending
  have g := closed b s reverseQuiet
  rw [reverseDuration,←run_add] at g
  refine ⟨a.off ?_,g.2⟩
  intro j t
  have w := g.1 (j+1) t
  rwa [show d+41-41*↑(j+1:Nat)=d-41*↑j by omega] at w

end Interrupt
end Rule30.Coupler
