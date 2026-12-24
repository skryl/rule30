import Rule30.CouplerStripeWeftMachine

/-! The two restored zeros complete an independent counter
header. The final accumulator controls its release, immediately
followed by the latch. -/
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

theorem guard (m : Nat) :
    seed (arm m false []) (↑(pin m)-2)=false ∧
    seed (arm m false []) (↑(pin m)-1)=false := by
  have a (n : Nat) :
      atBit (copies block0 n (Splice.tip false [])) (6*n+11)=false ∧
      atBit (copies block0 n (Splice.tip false [])) (6*n+12)=false := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      rw [show 6*(n+1)+11=6*n+11+6 by omega,show 6*(n+1)+12=6*n+12+6 by omega]
      exact ih
  rw [seed,seed,Splice.position,if_neg (by omega),if_neg (by omega),
    show ((↑(24+12*m:Nat):Int)-2-1).toNat=6*(2*m)+11+10 by omega,
    show ((↑(24+12*m:Nat):Int)-1-1).toNat=6*(2*m)+12+10 by omega]
  exact a (2*m)

variable {x : Row} {m : Nat} {ps : Program} {z : Bits}

theorem Loaded.commit (h : Loaded x ⟨m,false⟩ ps z) :
    let y := run x (1+2*ps.length)
    Dock.Prepared y m ∧ y ↑(pin m)=fold ps z.1 ∧
    y (↑(pin m)+1)=(trace ps z).2 ∧ Dock.Countdown y m (fold ps z.1) := by
  obtain ⟨f,c⟩ := h.status (a:=ps) (b:=[]) (List.append_nil _).symm
  simp only [Fits,endAt,lift,List.length_nil,Int.natCast_zero,Int.add_zero,Int.sub_zero,
    chain,Clean,tape,total,show false.toNat=0 from rfl] at c f
  let y := run x (1+2*ps.length)
  obtain ⟨g,k⟩ := guard m
  have u : y (↑(pin m)-2)=false := c.1
  have v : y (↑(pin m)-1)=false := by
    rw [show (↑(pin m):Int)-1=↑(pin m)-2+↑(1:Nat) by omega];exact c.2.1
  have p : Dock.Prepared y m := by
    intro i l t
    by_cases a : i=↑(pin m)-2
    · rw [a,u,g]
    by_cases b : i=↑(pin m)-1
    · rw [b,v,k]
    exact f i l (by omega)
  have b : y ↑(pin m)=fold ps z.1 := by
    have e := c.2.2.1
    rw [show (↑(pin m):Int)-2+↑(2:Nat)=↑(pin m) by omega] at e
    exact e
  refine ⟨p,b,?_,b ▸ p.free⟩
  have e := c.2.2.2
  rw [show (↑(pin m):Int)-2+↑(3:Nat)=↑(pin m)+1 by omega] at e
  exact e

theorem Loaded.serial {f : Bool → Bool → Bool} {v : Word}
    (h : Loaded x ⟨m,false⟩ (compile f v) z) :
    Dock.Countdown (run x (1+2*v.length)) m (v.foldl (fun s d => f d s) z.1) := by
  have g := h.commit.2.2.2
  rw [Weft.serial,compile,List.length_map] at g
  exact g

end Rule30.WriteChain.Weft
