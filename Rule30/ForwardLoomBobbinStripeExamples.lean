import Rule30.ForwardLoomBobbinStripeReader

namespace Rule30.ForwardLoom.Bobbin.Stripe
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet (Has)

/-! Exact dates for arbitrary first marked positions, plus two
mixed-phase counterexamples to an unrestricted equivalence. -/

def single (j : Nat) : Word :=
  List.replicate j false ++ [true] ++ List.replicate (3-j%5) false

theorem singleLength (j : Nat) : (single j).length=j+1+(3-j%5) := by simp [single];omega
theorem singleBit (j i : Nat) : input (single j) i=true ↔ i=j := by
  rw [input,single]
  by_cases a : i<j
  · rw [List.getElem?_append_left (by simp;omega),List.getElem?_append_left (by simpa),
      List.getElem?_replicate]
    simp [a,show i≠j by omega]
  by_cases b : i=j
  · subst i
    rw [List.getElem?_append_left (by simp),List.getElem?_append_right (by simp),List.length_replicate,
      Nat.sub_self]
    simp
  rw [List.getElem?_append_right (by simp;omega),List.getElem?_replicate]
  simp [b]
  split <;> simp

theorem singleNear (j : Nat) : Nearest (single j) j := by
  have g := (singleBit j j).mpr rfl
  have l := inputBound g
  have p := (endRoom (single j)).1
  refine ⟨by omega,?_,by simp [present,g]⟩
  exact fun i h => Bool.eq_false_iff.mpr fun t => Nat.ne_of_lt h ((singleBit _ _).mp t)

theorem singleDomain (j : Nat) (a : j%5≤3) : Domain (single j) := by
  by_cases h : j%5=3
  · exact .inl (fun i u => by rw [(singleBit _ _).mp u];exact h)
  refine .inr ⟨by rw [singleLength];omega,?_⟩
  exact fun i u => by rw [(singleBit _ _).mp u];exact h

theorem delay (n : Nat) :
    let w := single (5*n+3)
    reader (board w) ∧ First (board w) 0 (7488+11739*n) := by
  have e : (5*n+3)%5=3 := by omega
  have k := (singleNear (5*n+3)).ordered e
  rw [show (5*n+3)/5=n by omega] at k
  exact ⟨(coupled (singleDomain _ (Nat.le_of_eq e))).mp ⟨_,k.1.1⟩,k.1⟩

theorem noDelay (n : Nat) :
    let w := single (5*n+2)
    ¬reader (board w) ∧ quiet (board w) := by
  have e := (singleNear (5*n+2)).quiet (by omega)
  exact ⟨fun h => by
    obtain ⟨t,g⟩ := (coupled (singleDomain _ (by omega))).mpr h
    exact e t g,e⟩

def wrong : Word := [false,false,false,true,true,true,true,true,false]
def missed : Word := [true,false,false,true]

theorem survival : ¬Port.drains wrong := by
  rw [Port.drains,Fifo.halt]
  rintro ⟨n,h⟩
  by_cases b : n<4
  · have z : ∀i : Fin 4,(Fifo.turns (Fifo.scan 0 wrong) i.val).ones≠[] := by decide +kernel
    exact z ⟨n,b⟩ h
  have q : Fifo.turns (Fifo.scan 0 wrong) 4=⟨4,[0]⟩ := rfl
  have v : Fifo.Depth.Open [0] := by
    refine ⟨List.cons_ne_nil _ _,?_⟩
    intro r l
    rw [List.mem_singleton] at l
    rw [l];decide
  rw [show n=4+(n-4) by omega,Fifo.turns.add,q] at h
  exact Fifo.Depth.survives _ v _ h

theorem falsePositive : First (board wrong) 0 7488 ∧ ¬reader (board wrong) := by
  have h : Nearest wrong 3 := by
    refine ⟨by decide,?_,by decide⟩
    intro i l
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> rfl
  exact ⟨(h.ordered (by decide)).1,fun a => survival ((exactReader _).mp a)⟩

theorem falseNegative : quiet (board missed) ∧ reader (board missed) := by
  have h : Nearest missed 0 := ⟨by decide,fun _ l => (Nat.not_lt_zero _ l).elim,by decide⟩
  rw [exactReader,Port.drains,Fifo.halt]
  exact ⟨h.quiet (by decide),5,rfl⟩

end Rule30.ForwardLoom.Bobbin.Stripe
