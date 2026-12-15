import Rule30.ForwardLoomToggleMask

/-! Correlated profiles on the Flare wave. The masks contain just
the reachable ten-bit words including both higher continuations. -/
namespace Rule30.ForwardLoom.Toggle
open Rotor.Front.Pair.Compass.Queue.Flare

def profile (m : Bool) : Nat → Nat
  | 0 => if m then 2^609 else 2^49+2^817
  | 1 => if m then 2^946 else 2^90+2^474+2^602
  | 2 => if m then 2^318 else 2^150+2^406+2^918
  | 3 => if m then 2^450+2^962 else 2^242+2^498+2^754+2^1010
  | 4 => if m then 2^204 else 2^60+2^572
  | 5 => if m then 2^375+2^887 else 2^71+2^583+2^839
  | 6 => if m then 2^545 else 2^465+2^721+2^977
  | 7 => if m then 2^882 else 2^90+2^602
  | 8 => if m then 2^574 else 2^406+2^918
  | 9 => if m then 2^834 else 2^242+2^754
  | 10 => if m then 2^718 else 2^62+2^574
  | 11 => if m then 2^626 else 2^66+2^578+2^834
  | 12 => if m then 2^829 else 2^461+2^717+2^973
  | 13 => if m then 2^453 else 2^117+2^629
  | 14 => if m then 2^216 else 2^296+2^808
  | 15 => if m then 2^332+2^844 else 2^492+2^1004
  | 16 => if m then 2^751 else 2^79
  | 17 => if m then 2^545 else 2^241+2^753
  | 18 => if m then 2^740 else 2^52+2^564
  | 19 => if m then 2^574 else 2^86+2^598+2^854
  | 20 => if m then 2^647 else 2^423+2^679+2^935
  | 21 => if m then 2^712 else 2^184+2^696
  | 22 => if m then 2^249 else 2^281+2^793
  | 23 => if m then 2^271+2^783 else 2^431+2^943
  | 24 => if m then 2^800 else 2^320
  | 25 => if m then 2^496 else 2^352+2^864
  | 26 => if m then 2^49 else 2^609
  | _ => 0

set_option maxHeartbeats 2000000 in
private theorem route : ∀ m : Bool, ∀ i : Fin 26,
    check (phase (i.val+2)) (decide ((i.val+2)%2=1)) 10
      (profile m i.val) (profile m (i.val+1))=true := by decide +kernel

theorem valid (m : Bool) {t : Nat} (h : t<26) :
    Valid (phase (t+2)) (decide ((t+2)%2=1)) 10
      (profile m t) (profile m (t+1)) :=
  proof (by decide) (route m ⟨t,h⟩)

/-- Right after changing one carried zero, these twelve-cell
profiles reach the ordinary stationary shield. -/
def absorb : Nat → Nat
  | 0 => 2^2455
  | 1 => 2^3824
  | 2 => 2^537
  | 3 => 2^1839+2^3887
  | 4 => 2^480+2^2528
  | 5 => 2^561+2^2609+2^3633
  | 6 => 2^858+2^1882+2^2906+2^3930
  | 7 => 2^330+2^1354+2^2378+2^3402
  | _ => 0

set_option maxHeartbeats 2000000 in
private theorem stop : ∀ j : Fin 7, check (122+39*↑j.val) false 12
    (absorb j.val) (absorb (j.val+1))=true := by decide +kernel

theorem locked {t : Nat} (h : t<7) :
    Valid (122+39*↑t) false 12 (absorb t) (absorb (t+1)) :=
  proof (by decide) (stop ⟨t,h⟩)

end Rule30.ForwardLoom.Toggle
