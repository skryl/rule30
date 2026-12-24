import Rule30.CouplerStripeDockCarrier

/-! At the very first turn the whole row is in the growing
reversible-word family, whether or not the eastern carrier ever sends
a command. The periodic return involves only an eastern segment. -/
namespace Rule30.WriteChain.Dock
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

private theorem collect (x : Row) (a : Int) (n : Nat) (h : ∀j≥a+↑n,x j=false) :
    ∃v : Word,Final true v ∧ ∀j : Nat,x (a+↑j)=atBit v j := by
  induction n generalizing a with
  | zero => exact ⟨[],rfl,fun j => h _ (by omega)⟩
  | succ n ih =>
    obtain ⟨v,f,g⟩ := ih (a+1) (fun j l => h j (by omega))
    have e (b : Bool) (p : b=x a) : ∀j : Nat,x (a+↑j)=atBit (b::v) j := by
      intro j
      cases j with
      | zero => rw [Int.natCast_zero,Int.add_zero,p];rfl
      | succ j =>
        rw [show a+↑(j+1:Nat)=a+1+↑j by omega]
        exact g j
    cases v with
    | cons b w => exact ⟨x a::b::w,f,e _ rfl⟩
    | nil =>
      cases c : x a with
      | true => exact ⟨[true],rfl,e _ c.symm⟩
      | false =>
        refine ⟨[],rfl,fun j => ?_⟩
        cases j with
        | zero => rw [Int.natCast_zero,Int.add_zero,c];rfl
        | succ j => rw [show a+↑(j+1:Nat)=a+1+↑j by omega];exact g j

private theorem packet {x y : Row} (h : Near x y 12)
    (a : Int) (n : Nat) (l : a+↑n≤13) :
    Center.Reverse.word x a n=Center.Reverse.word y a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Center.Reverse.word,Center.Reverse.word,h _ (by omega),ih _ (by omega)]

private theorem rootOf {v : Word} {m : Nat} (f : Final true v)
    (h : Near (seed v) (seed (arm m false [])) 12) : Root v := by
  have r := Splice.stamped m false []
  have g : atBit v 0=true := h 1 (by decide)
  have p : normal v := by
    cases v with
    | nil => contradiction
    | cons b w =>
      have a : b=true := g
      rw [a];rfl
  refine ⟨p,f,⟨alternating,by decide,fun i l => (started _).1 _ (by omega),?_⟩,?_⟩
  · rw [packet h _ _ (by decide)]
    exact r.2.2.1.2.2.2
  rcases r.2.2.2 with a|a
  · left
    exact ((h.after 1) 10 (by decide)).trans a
  right
  exact ((h.after 1) 11 (by decide)).trans a

structure Growing (x : Row) : Prop where
  west : Stripe.Gate x stripe (-55)
  launch : ∃v : Word,run x 14=seed v ∧ Root v ∧ (∀n,Live v n)

theorem growth {p : Code} {w m u : Nat} (a : Ready (field p m) (p 0) m u)
    (e : bounded p w) : Growing (field p m) := by
  let x := field p m
  have b := vanish e m
  have c : Tail (ray x 14) Stripe.blank (edge m w) := by
    rw [show (14:Nat)=4+10 by decide,Stripe.rayAdd]
    have h : ray Stripe.blank 10=Stripe.blank := by
      generalize (10:Nat)=n
      induction n with
      | zero => rw [Stripe.atZero]
      | succ n ih => funext i;rw [Stripe.onRay,ih];rfl
    intro i l
    rw [Stripe.rayTail b 10 i l,h]
  have h : ∀j≥(1:Int)+↑(edge m w+14:Nat),run x 14 j=false := by
    intro j l
    have r := c (j-14) (by omega)
    rw [ray,offset,show j-14+↑(14:Nat)=j by omega] at r
    exact r
  obtain ⟨v,f,g⟩ := collect (run x 14) 1 (edge m w+14) h
  have z : Near (run x 14) (seed (arm m false [])) 12 :=
    fun i l => a.initial i (by rw [Splice.position];omega)
  have u : run x 14=seed v := by
    funext i
    by_cases l : i≤0
    · rw [z _ (by omega),seed,seed,if_pos l,if_pos l]
    rw [seed,if_neg l,←g,show 1+↑(i-1).toNat=i by omega]
  rw [u] at z
  have r := rootOf f z
  refine ⟨?_,v,u,r,r.live⟩
  have d := Stripe.rewind (x:=x) (t:=14) (a:=1) (z:=stripe) (by
    rw [u];exact r.2.2.1)
  exact d

end Rule30.WriteChain.Dock
