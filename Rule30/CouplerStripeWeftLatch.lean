import Rule30.CouplerStripeWeftLaunch

/-! Move the active pair one site west. Three reset zeros now
complete the same counter header, so the conditional write into the
latch controls the release. -/
namespace Rule30.WriteChain.Weft
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Dock (current turn shift slot)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Strip.Launch (copies block0 west0)

theorem guard3 (m : Nat) : seed (arm m false []) (↑(pin m)-3)=false := by
  have a (n : Nat) :
      atBit (copies block0 n (Splice.tip false [])) (6*n+10)=false := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show 6*(n+1)+10=6*n+10+6 by omega]
      exact ih
  rw [seed,Splice.position,if_neg (by omega),
    show ((↑(24+12*m:Nat):Int)-3-1).toNat=6*(2*m)+10+10 by omega]
  exact a (2*m)

variable {x : Row} {m : Nat} {ps : Program} {z : Bits}

theorem Loaded.latch (h : Loaded x ⟨m,true⟩ ps z) (a : (trace ps z).1=false) :
    let y := run x (1+2*ps.length)
    Dock.Prepared y m ∧ y ↑(pin m)=(trace ps z).2 ∧ Dock.Countdown y m (trace ps z).2 := by
  obtain ⟨f,c⟩ := h.status (a:=ps) (b:=[]) (List.append_nil _).symm
  simp only [Fits,endAt,lift,List.length_nil,Int.natCast_zero,Int.add_zero,Int.sub_zero,
    chain,Clean,tape,show true.toNat=1 from rfl,a] at c f
  let y := run x (1+2*ps.length)
  obtain ⟨g,k⟩ := guard m
  have u : y (↑(pin m)-3)=false := by
    rw [show (↑(pin m):Int)-3=↑(pin m)-2-↑(1:Nat) by omega];exact c.1
  have v : y (↑(pin m)-2)=false := by
    rw [show (↑(pin m):Int)-2=↑(pin m)-2-↑(1:Nat)+↑(1:Nat) by omega];exact c.2.1
  have w : y (↑(pin m)-1)=false := by
    rw [show (↑(pin m):Int)-1=↑(pin m)-2-↑(1:Nat)+↑(2:Nat) by omega];exact c.2.2.1
  have p : Dock.Prepared y m := by
    intro i l t
    by_cases e : i=↑(pin m)-3
    · rw [e,u,guard3]
    by_cases e' : i=↑(pin m)-2
    · rw [e',v,g]
    by_cases e'' : i=↑(pin m)-1
    · rw [e'',w,k]
    exact f i l (by omega)
  have b : y ↑(pin m)=(trace ps z).2 := by
    have e := c.2.2.2
    rw [show (↑(pin m):Int)-2-↑(1:Nat)+↑(3:Nat)=↑(pin m) by omega] at e
    exact e
  exact ⟨p,b,b ▸ p.free⟩

end Rule30.WriteChain.Weft
