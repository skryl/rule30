import Rule30.WatchHeadShadowRetain

/-! Every address in the periodic exterior admits both polarities
of the local operation within fifteen ticks. A parallel mask checks
all 233 offsets in the clock card, including the upper seam. -/
namespace Rule30.HeadShadow
open Packet Plan.Packed Ruler HeadChip HeadFork
open HeadLift (beat drive belt Rail Quiet)
open Quad.Glider.Courier (Below paste)

def packet (p : Nat) := join 1 233 (Card.pace.field p) (cap p)

def mark (z : Nat) (b : Bool) :=
  (if b then z else z ^^^ ones 233) &&&
  ((z >>> 1) ^^^ ones 233) &&& ((z >>> 2) ||| (z >>> 3))

def seen (z : Nat) (b : Bool) : Nat → Nat
  | 0 => 0
  | t+1 => seen z b t ||| mark (evolve z t) b

theorem markBit (z : Nat) (b : Bool) (i : Nat) (l : i<233)
    (h : (mark z b).testBit i=true) :
    z.testBit i=b ∧ z.testBit (i+1)=false ∧
    (z.testBit (i+2)=true ∨ z.testBit (i+3)=true) := by
  cases b <;> simp [mark,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,
    Nat.testBit_shiftRight,Nat.add_comm _ i,l] at h <;> exact ⟨h.1.1,h.1.2,h.2⟩

theorem foundBit (z : Nat) (b : Bool) (i n : Nat) (l : i<233)
    (h : (seen z b n).testBit i=true) :
    ∃ t<n,(evolve z t).testBit i=b ∧ (evolve z t).testBit (i+1)=false ∧
      ((evolve z t).testBit (i+2)=true ∨ (evolve z t).testBit (i+3)=true) := by
  induction n with
  | zero => simp [seen] at h
  | succ n ih =>
    rw [seen,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with a|a
    · obtain ⟨t,u,v⟩ := ih a
      exact ⟨t,by omega,v⟩
    exact ⟨n,by omega,markBit _ _ _ l a⟩

set_option maxHeartbeats 2000000 in
theorem covered (p : Fin 15) (b : Bool) :
    seen (packet p.val) b 15 &&& ones 233=ones 233 := by
  decide +revert +kernel

variable {x : Row} {j : Int} {p : Nat}

theorem phase (p : Nat) (b : Bool) (i : Nat) (l : i<233) :
    (seen (packet p) b 15).testBit i=true := by
  have h := covered ⟨p%15,by omega⟩ b
  dsimp only [packet,cap] at h
  rw [Card.samePhase _ (p:=p%15) (r:=p) (by omega),
    Card.samePhase _ (p:=p%15+8) (r:=p+8) (by omega)] at h
  have k := congrArg (fun u : Nat => u.testBit i) h
  simpa [Nat.testBit_and,l,packet,cap] using k

theorem active (h : Has x j 466 (packet p)) (i : Nat) (l : i<233) (b : Bool) :
    ∃ t<15,frame x t (j+↑i)=b ∧ Probe (frame x t) (j+↑i) := by
  obtain ⟨t,u,f,g,k⟩ := foundBit _ _ _ _ l (phase p b i l)
  have a := Quad.Glider.after h t (m:=236) (by omega)
  rw [a _ (by omega)] at f g
  rw [a _ (by omega),a _ (by omega)] at k
  rw [show j+↑(i+1:Nat)=j+↑i+1 by omega] at g
  rw [show j+↑(i+2:Nat)=j+↑i+2 by omega,show j+↑(i+3:Nat)=j+↑i+3 by omega] at k
  refine ⟨t,u,f,g,Or.inr ?_⟩
  rw [HeadGauge.tick,g,show j+↑i+1+1=j+↑i+2 by omega,
    show j+↑i+1+2=j+↑i+3 by omega]
  rcases k with e|e <;> simp [e]

end Rule30.HeadShadow
