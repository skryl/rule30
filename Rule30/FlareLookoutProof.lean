import Rule30.FlareLookoutCone

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
open Center.Reverse (word short crop)
open Center (word_bit)
set_option Elab.async false

set_option maxHeartbeats 8000000

private theorem andCut {a b : Bool} (h : b=false) :
    (a && b)=false := by rw [h,Bool.and_false]

private theorem branch16x1495390 : continues 16 1495390=false :=
  prune (by decide +kernel) (by decide +kernel)
private theorem branch13x449067 : continues 13 449067=false :=
  prune (by decide +kernel) (by decide +kernel)
private theorem branch14x898135 : continues 14 898135=false :=
  prune (andCut branch13x449067) (by decide +kernel)
private theorem branch15x1796271 : continues 15 1796271=false :=
  prune (andCut branch14x898135) (by decide +kernel)
private theorem branch16x3592542 : continues 16 3592542=false :=
  prune (andCut branch15x1796271) (by decide +kernel)
private theorem branch17x2990780 : continues 17 2990780=false :=
  prune (andCut branch16x1495390) (andCut branch16x3592542)
private theorem branch18x1787256 : continues 18 1787256=false :=
  prune (by decide +kernel) (andCut branch17x2990780)
private theorem branch19x3574513 : continues 19 3574513=false :=
  prune (andCut branch18x1787256) (by decide +kernel)
private theorem branch20x2954723 : continues 20 2954723=false :=
  prune (by decide +kernel) (andCut branch19x3574513)
private theorem branch21x1715143 : continues 21 1715143=false :=
  prune (by decide +kernel) (andCut branch20x2954723)
private theorem branch22x3430286 : continues 22 3430286=false :=
  prune (andCut branch21x1715143) (by decide +kernel)
private theorem branch23x2666268 : continues 23 2666268=false :=
  prune (by decide +kernel) (andCut branch22x3430286)
private theorem branch24x1138232 : continues 24 1138232=false :=
  prune (by decide +kernel) (andCut branch23x2666268)
private theorem branch25x2276465 : continues 25 2276465=false :=
  prune (andCut branch24x1138232) (by decide +kernel)
private theorem branch26x358626 : continues 26 358626=false :=
  prune (by decide +kernel) (andCut branch25x2276465)
private theorem branch27x717253 : continues 27 717253=false :=
  prune (andCut branch26x358626) (by decide +kernel)
private theorem branch28x1434506 : continues 28 1434506=false :=
  prune (andCut branch27x717253) (by decide +kernel)
private theorem branch29x2869013 : continues 29 2869013=false :=
  prune (andCut branch28x1434506) (by decide +kernel)
private theorem branch30x1543723 : continues 30 1543723=false :=
  prune (by decide +kernel) (andCut branch29x2869013)
private theorem branch29x1820437 : continues 29 1820437=false :=
  prune (by decide +kernel) (by decide +kernel)
private theorem branch20x2121187 : continues 20 2121187=false :=
  prune (by decide +kernel) (by decide +kernel)
private theorem branch21x48071 : continues 21 48071=false :=
  prune (by decide +kernel) (andCut branch20x2121187)
private theorem branch22x96142 : continues 22 96142=false :=
  prune (andCut branch21x48071) (by decide +kernel)
private theorem branch23x192284 : continues 23 192284=false :=
  prune (andCut branch22x96142) (by decide +kernel)
private theorem branch24x384568 : continues 24 384568=false :=
  prune (andCut branch23x192284) (by decide +kernel)
private theorem branch25x769137 : continues 25 769137=false :=
  prune (andCut branch24x384568) (by decide +kernel)
private theorem branch25x2866289 : continues 25 2866289=false :=
  prune (by decide +kernel) (by decide +kernel)
private theorem branch26x1538274 : continues 26 1538274=false :=
  prune (andCut branch25x769137) (andCut branch25x2866289)
private theorem branch20x3136995 : continues 20 3136995=false :=
  prune (by decide +kernel) (by decide +kernel)
private theorem branch21x2079687 : continues 21 2079687=false :=
  prune (by decide +kernel) (andCut branch20x3136995)
private theorem branch22x4159374 : continues 22 4159374=false :=
  prune (andCut branch21x2079687) (by decide +kernel)
private theorem branch23x4124444 : continues 23 4124444=false :=
  prune (by decide +kernel) (andCut branch22x4159374)
private theorem branch24x4054584 : continues 24 4054584=false :=
  prune (by decide +kernel) (andCut branch23x4124444)
private theorem branch25x3914865 : continues 25 3914865=false :=
  prune (by decide +kernel) (andCut branch24x4054584)
private theorem branch26x3635426 : continues 26 3635426=false :=
  prune (by decide +kernel) (andCut branch25x3914865)
private theorem branch27x3076549 : continues 27 3076549=false :=
  prune (andCut branch26x1538274) (andCut branch26x3635426)
private theorem branch28x1958794 : continues 28 1958794=false :=
  prune (by decide +kernel) (andCut branch27x3076549)
private theorem branch27x4125125 : continues 27 4125125=false :=
  prune (by decide +kernel) (by decide +kernel)
private theorem branch28x4055946 : continues 28 4055946=false :=
  prune (by decide +kernel) (andCut branch27x4125125)
private theorem branch29x3917589 : continues 29 3917589=false :=
  prune (andCut branch28x1958794) (andCut branch28x4055946)
private theorem branch30x3640875 : continues 30 3640875=false :=
  prune (andCut branch29x1820437) (andCut branch29x3917589)
private theorem branch31x3087446 : continues 31 3087446=false :=
  prune (andCut branch30x1543723) (andCut branch30x3640875)
private theorem branch32x1980588 : continues 32 1980588=false :=
  prune (by decide +kernel) (andCut branch31x3087446)
private theorem branch33x3961176 : continues 33 3961176=false :=
  prune (andCut branch32x1980588) (by decide +kernel)
private theorem branch34x3728049 : continues 34 3728049=false :=
  prune (by decide +kernel) (andCut branch33x3961176)
private theorem branch35x3261794 : continues 35 3261794=false :=
  prune (by decide +kernel) (andCut branch34x3728049)
private theorem branch36x2329284 : continues 36 2329284=false :=
  prune (by decide +kernel) (andCut branch35x3261794)
private theorem branch37x464264 : continues 37 464264=false :=
  prune (by decide +kernel) (andCut branch36x2329284)
private theorem branch38x928528 : continues 38 928528=false :=
  prune (andCut branch37x464264) (by decide +kernel)
private theorem branch39x1857057 : continues 39 1857057=false :=
  prune (andCut branch38x928528) (by decide +kernel)

private theorem special56 : excluded 56=true := by
  have r : continues 39 (start 10 56)=false := branch39x1857057
  rw [excluded,r];decide +kernel

private theorem branch16x1323292 : continues 16 1323292=false :=
  prune (by decide +kernel) (by decide +kernel)
private theorem branch17x2646585 : continues 17 2646585=false :=
  prune (andCut branch16x1323292) (by decide +kernel)
private theorem branch18x1098867 : continues 18 1098867=false :=
  prune (by decide +kernel) (andCut branch17x2646585)
private theorem branch14x199751 : continues 14 199751=false :=
  prune (by decide +kernel) (by decide +kernel)
private theorem branch15x399502 : continues 15 399502=false :=
  prune (andCut branch14x199751) (by decide +kernel)
private theorem branch16x799004 : continues 16 799004=false :=
  prune (andCut branch15x399502) (by decide +kernel)
private theorem branch17x1598009 : continues 17 1598009=false :=
  prune (andCut branch16x799004) (by decide +kernel)
private theorem branch18x3196019 : continues 18 3196019=false :=
  prune (andCut branch17x1598009) (by decide +kernel)
private theorem branch19x2197734 : continues 19 2197734=false :=
  prune (andCut branch18x1098867) (andCut branch18x3196019)
private theorem branch20x201165 : continues 20 201165=false :=
  prune (by decide +kernel) (andCut branch19x2197734)
private theorem branch21x402331 : continues 21 402331=false :=
  prune (andCut branch20x201165) (by decide +kernel)
private theorem branch22x804663 : continues 22 804663=false :=
  prune (andCut branch21x402331) (by decide +kernel)
private theorem branch23x1609327 : continues 23 1609327=false :=
  prune (andCut branch22x804663) (by decide +kernel)
private theorem branch24x3218655 : continues 24 3218655=false :=
  prune (andCut branch23x1609327) (by decide +kernel)
private theorem branch25x2243007 : continues 25 2243007=false :=
  prune (by decide +kernel) (andCut branch24x3218655)
private theorem branch26x291711 : continues 26 291711=false :=
  prune (by decide +kernel) (andCut branch25x2243007)
private theorem branch27x583423 : continues 27 583423=false :=
  prune (andCut branch26x291711) (by decide +kernel)
private theorem branch28x1166846 : continues 28 1166846=false :=
  prune (andCut branch27x583423) (by decide +kernel)
private theorem branch29x2333693 : continues 29 2333693=false :=
  prune (andCut branch28x1166846) (by decide +kernel)
private theorem branch30x473083 : continues 30 473083=false :=
  prune (by decide +kernel) (andCut branch29x2333693)
private theorem branch31x946166 : continues 31 946166=false :=
  prune (andCut branch30x473083) (by decide +kernel)
private theorem branch32x1892332 : continues 32 1892332=false :=
  prune (andCut branch31x946166) (by decide +kernel)
private theorem branch33x3784664 : continues 33 3784664=false :=
  prune (andCut branch32x1892332) (by decide +kernel)
private theorem branch34x3375025 : continues 34 3375025=false :=
  prune (by decide +kernel) (andCut branch33x3784664)
private theorem branch35x2555746 : continues 35 2555746=false :=
  prune (by decide +kernel) (andCut branch34x3375025)
private theorem branch36x917188 : continues 36 917188=false :=
  prune (by decide +kernel) (andCut branch35x2555746)
private theorem branch35x3604322 : continues 35 3604322=false :=
  prune (by decide +kernel) (by decide +kernel)
private theorem branch36x3014340 : continues 36 3014340=false :=
  prune (by decide +kernel) (andCut branch35x3604322)
private theorem branch37x1834376 : continues 37 1834376=false :=
  prune (andCut branch36x917188) (andCut branch36x3014340)
private theorem branch37x3931528 : continues 37 3931528=false :=
  prune (by decide +kernel) (by decide +kernel)
private theorem branch38x3668752 : continues 38 3668752=false :=
  prune (andCut branch37x1834376) (andCut branch37x3931528)
private theorem branch39x3143201 : continues 39 3143201=false :=
  prune (by decide +kernel) (andCut branch38x3668752)

private theorem special95 : excluded 95=true := by
  have r : continues 39 (start 14 95)=false := branch39x3143201
  rw [excluded,r];decide +kernel


private theorem others : ∀ i : Fin 128, i.val≠56 → i.val≠95 → excluded i.val=true := by
  decide +kernel

theorem bound : ∀ i : Fin 128, excluded i.val=true := by
  intro i
  by_cases u : i.val=56
  · rw [u];exact special56
  by_cases v : i.val=95
  · rw [v];exact special95
  exact others i u v

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
