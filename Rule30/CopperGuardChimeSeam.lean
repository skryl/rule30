import Rule30.CopperGuardChimeBeat

/-!
At phase zero the protected nine-cell seam cannot equal the periodic
medium. A sufficiently long interval without a clock failure far to
the east would force just that equality.
-/
namespace Rule30.Copper.GuardChime
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open ForwardLoom.Echo (reading western)
open Plan.Packed (pack pack_bit pack_lt)

open Center.Reverse (word)
open Queue.Flare (shield)

def medium : Row := fun i => Queue.Flare.bit (12+i)

theorem segment {x y : Row} (i : Int) (n : Nat)
    (h : ∀ k, i≤k → k<i+↑n → x k=y k) : word x i n=word y i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [word,word,h _ (by omega) (by omega),ih _ (fun k l u => h k (by omega) (by omega))]

variable (p : Program) {s : Nat}

theorem plate (d : s%11=0) (i : Int) (l : i<6) : run (stock p) s i=medium i := by
  obtain ⟨a,b⟩ := clean p
  rw [(a.protected b _).1 i l,d,medium]
  exact same (by unfold gate;omega)

theorem seam (d : s%11=0) : ¬∀i,6≤i → i≤14 → run (stock p) s i=medium i := by
  intro h
  obtain ⟨a,b⟩ := clean p
  have v := (a.protected b s).2
  change (shield (s%11)).testBit (word (run (stock p) s) 6 9)=true at v
  rw [d,segment (y:=medium) _ _ (fun k u z => h k u (by omega))] at v
  exact (by decide +kernel : (shield 0).testBit (word medium 6 9)≠true) v

theorem gap (d : s%11=0) :
    ¬∀i,-(↑width:Int)≤i → i≤↑width → Beat (stock p) s i := by
  intro h
  obtain ⟨a,b,l,r,e⟩ := duplicate (stock p) s
  apply seam p d
  intro i u v
  let k := (station b-i).toNat
  have w : station a<station b := by unfold station;omega
  have m : station b≤↑width := by unfold station width;omega
  have o : 15≤station a := by unfold station;omega
  have t : station b-↑k=i := by unfold k;omega
  have j : station a-↑k<6 := by unfold station k;unfold station at *;omega
  have g := extend e w k (fun z q y => h z (by omega) (by omega))
  have q : run (stock p) s (station a-↑k)=run (stock p) s (station b-↑k) :=
    congrArg Prod.fst (g 0 (by decide))
  rw [plate p d _ j,t] at q
  rw [←q,medium,medium]
  exact same (by unfold station at *;omega)

theorem forced (d : s%11=0) (n : Nat) (l : width≤n) :
    ∃ j≤n+width, reading (stock p) n (s+j)≠reading (stock p) n (s+j+11) := by
  apply Classical.byContradiction
  intro e
  apply gap p d
  intro i a b
  let k := ((↑n:Int)-i).toNat
  have g := western (x:=stock p) (y:=stock p) (i:=n) (t:=s) (u:=s+11) (d:=k)
    (fun j r => by
      rw [show s+11+j=s+j+11 by omega]
      exact Classical.byContradiction fun f => e ⟨j,by unfold k at r;omega,f⟩)
  rw [show (↑n:Int)-↑k=i by unfold k;omega] at g
  exact congrArg Prod.fst g

end Rule30.Copper.GuardChime
