import Rule30.BobbinRelayRailTwinStageTurnGatedParityReturnSlice

/-!
The finite gate certificate holds regardless of the complete eastern input.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open WriteChain.Strip (normal Final atBit)

def Mark (u : Text) :=
  normal u ∧ Final true u ∧ Coupler.Stripe.Form (WriteChain.Strip.packed u 0 10) ∧
  ¬Coupler.Stripe.Form (Center.Reverse.word (Rule30.step (WriteChain.Strip.seed u)) 5 10)

theorem value {f : Nat → Bool} {y : Row} {j n : Nat} {l : Int}
    (h : ∀r<n,y (l+↑r)=f (j+r)) :
    Center.Reverse.word y l n=prefixValue f j n := by
  induction n generalizing l j with
  | zero => rfl
  | succ n ih =>
    have v := h 0 (by omega)
    rw [Int.natCast_zero,Int.add_zero,Nat.add_zero] at v
    rw [Center.Reverse.word,prefixValue,v,ih]
    intro i q
    rw [show l+1+↑i=l+↑(i+1 : Nat) by omega,show j+1+i=j+(i+1) by omega,h _ (by omega)]

variable {x : Tape} {n : Nat} {b c p : Bool}

theorem marked (r : x 0=true) (d : drop x n=tape (entry b c p)) :
    Mark (block x (n+(entry b c p).ray+1)) := by
  let e := entry b c p
  let u := block x (n+e.ray+1)
  have g : 46≤e.ray := (limits b c p).2.2.1
  have y : ∀j : Nat,j<15 → WriteChain.Strip.seed u (1+↑j)=pastBit e j := by
    intro j h
    rw [WriteChain.Strip.seed,if_neg (by omega),show (1+(j:Int)-1).toNat=j by omega]
    exact head d j (by unfold e at g;omega)
  obtain ⟨a,f,z⟩ := found b c p
  refine ⟨?_,last r _ _,?_,?_⟩
  · have h := (head d 0 (Nat.zero_le _)).trans a
    change x (n+(entry b c p).ray)=true at h
    rw [block,h]
    rfl
  · rw [←WriteChain.Strip.firstTen,value (f:=pastBit e) (j:=0)]
    · exact f
    intro j h
    rw [Nat.zero_add,y _ (by omega)]
  rw [value (f:=laterBit e) (j:=0)]
  · exact z
  intro j h
  rw [Rule30.step,Nat.zero_add,laterBit,
    show (5:Int)+↑j-1=1+↑(j+3 : Nat) by omega,
    show (5:Int)+↑j+1=1+↑(j+5 : Nat) by omega,
    show (5:Int)+↑j=1+↑(j+4 : Nat) by omega,
    y _ (by omega),y _ (by omega),y _ (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
