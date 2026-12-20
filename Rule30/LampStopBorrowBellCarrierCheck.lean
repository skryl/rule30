import Rule30.LampStopBorrowBellCarrierStart
import Rule30.Packet

/-!
A finite check of the spatial return of the two trit words.
The phase after 12,994 steps will be read three ticks later.
All calculations here reduce inside the kernel.
-/
namespace Rule30.LampStop.Borrow.Bell.Carrier
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 12000

def length (a : Bool) : Nat := if a then 5000 else 4994
def key (a : Bool) : Pair := (if a then (131149444, 266153703) else (219342919, 231927423))
def exit (a : Bool) : Pair := (if a then (150611408, 268150236) else (262298888, 263871951))

theorem plus (v : Pair) (n m : Nat) : seek v (n+m)=seek (seek v n) m := by
  induction n generalizing v with
  | zero => rw [Nat.zero_add,seek]
  | succ n ih => rw [Nat.succ_add,seek,seek,ih]

theorem initial (a : Bool) : seek (start a) (length a)=(key a) := by
  cases a
  · change seek (268018504, 268419022) 4994=(219342919, 231927423)
    rw [show 4994=768+4226 by decide,plus,show seek (268018504, 268419022) 768=(111218677, 247328757) by decide +kernel]
    rw [show 4226=768+3458 by decide,plus,show seek (111218677, 247328757) 768=(148758477, 268296189) by decide +kernel]
    rw [show 3458=768+2690 by decide,plus,show seek (148758477, 268296189) 768=(89642044, 98031615) by decide +kernel]
    rw [show 2690=768+1922 by decide,plus,show seek (89642044, 98031615) 768=(81502780, 117416959) by decide +kernel]
    rw [show 1922=768+1154 by decide,plus,show seek (81502780, 117416959) 768=(245859676, 246937054) by decide +kernel]
    rw [show 1154=768+386 by decide,plus,show seek (245859676, 246937054) 768=(120363145, 121437421) by decide +kernel]
    decide +kernel
  · change seek (268340283, 268369723) 5000=(131149444, 266153703)
    rw [show 5000=768+4232 by decide,plus,show seek (268340283, 268369723) 768=(91078529, 100515713) by decide +kernel]
    rw [show 4232=768+3464 by decide,plus,show seek (91078529, 100515713) 768=(156625831, 232258487) by decide +kernel]
    rw [show 3464=768+2696 by decide,plus,show seek (156625831, 232258487) 768=(204565456, 268004319) by decide +kernel]
    rw [show 2696=768+1928 by decide,plus,show seek (204565456, 268004319) 768=(63562704, 267254751) by decide +kernel]
    rw [show 1928=768+1160 by decide,plus,show seek (63562704, 267254751) 768=(179888025, 197124093) by decide +kernel]
    rw [show 1160=768+392 by decide,plus,show seek (179888025, 197124093) 768=(167144967, 234778623) by decide +kernel]
    decide +kernel

theorem cycle (a : Bool) : seek (key a) 12994=(exit a) := by
  cases a
  · change seek (219342919, 231927423) 12994=(262298888, 263871951)
    rw [show 12994=768+12226 by decide,plus,show seek (219342919, 231927423) 768=(63784229, 268269029) by decide +kernel]
    rw [show 12226=768+11458 by decide,plus,show seek (63784229, 268269029) 768=(107560264, 124370287) by decide +kernel]
    rw [show 11458=768+10690 by decide,plus,show seek (107560264, 124370287) 768=(56127573, 56590293) by decide +kernel]
    rw [show 10690=768+9922 by decide,plus,show seek (56127573, 56590293) 768=(229301163, 262929327) by decide +kernel]
    rw [show 9922=768+9154 by decide,plus,show seek (229301163, 262929327) 768=(19419380, 254303991) by decide +kernel]
    rw [show 9154=768+8386 by decide,plus,show seek (19419380, 254303991) 768=(116831338, 267843579) by decide +kernel]
    rw [show 8386=768+7618 by decide,plus,show seek (116831338, 267843579) 768=(47309434, 48233339) by decide +kernel]
    rw [show 7618=768+6850 by decide,plus,show seek (47309434, 48233339) 768=(5087092, 142450551) by decide +kernel]
    rw [show 6850=768+6082 by decide,plus,show seek (5087092, 142450551) 768=(105703861, 124710397) by decide +kernel]
    rw [show 6082=768+5314 by decide,plus,show seek (105703861, 124710397) 768=(83110269, 117188989) by decide +kernel]
    rw [show 5314=768+4546 by decide,plus,show seek (83110269, 117188989) 768=(244217385, 250510905) by decide +kernel]
    rw [show 4546=768+3778 by decide,plus,show seek (244217385, 250510905) 768=(265814034, 268435410) by decide +kernel]
    rw [show 3778=768+3010 by decide,plus,show seek (265814034, 268435410) 768=(215520883, 266311551) by decide +kernel]
    rw [show 3010=768+2242 by decide,plus,show seek (215520883, 266311551) 768=(173912432, 174062975) by decide +kernel]
    rw [show 2242=768+1474 by decide,plus,show seek (173912432, 174062975) 768=(220481294, 220710910) by decide +kernel]
    rw [show 1474=768+706 by decide,plus,show seek (220481294, 220710910) 768=(244079150, 251624238) by decide +kernel]
    decide +kernel
  · change seek (131149444, 266153703) 12994=(150611408, 268150236)
    rw [show 12994=768+12226 by decide,plus,show seek (131149444, 266153703) 768=(87872594, 100652894) by decide +kernel]
    rw [show 12226=768+11458 by decide,plus,show seek (87872594, 100652894) 768=(140940244, 259431382) by decide +kernel]
    rw [show 11458=768+10690 by decide,plus,show seek (140940244, 259431382) 768=(87394053, 87422973) by decide +kernel]
    rw [show 10690=768+9922 by decide,plus,show seek (87394053, 87422973) 768=(198880698, 268091322) by decide +kernel]
    rw [show 9922=768+9154 by decide,plus,show seek (198880698, 268091322) 768=(68322575, 133334511) by decide +kernel]
    rw [show 9154=768+8386 by decide,plus,show seek (68322575, 133334511) 768=(175074118, 201289599) by decide +kernel]
    rw [show 8386=768+7618 by decide,plus,show seek (175074118, 201289599) 768=(170728999, 187563959) by decide +kernel]
    rw [show 7618=768+6850 by decide,plus,show seek (170728999, 187563959) 768=(67426807, 126343671) by decide +kernel]
    rw [show 6850=768+6082 by decide,plus,show seek (67426807, 126343671) 768=(90492571, 225898207) by decide +kernel]
    rw [show 6082=768+5314 by decide,plus,show seek (90492571, 225898207) 768=(223298199, 225428119) by decide +kernel]
    rw [show 5314=768+4546 by decide,plus,show seek (223298199, 225428119) 768=(166258530, 166651875) by decide +kernel]
    rw [show 4546=768+3778 by decide,plus,show seek (166258530, 166651875) 768=(50167809, 50331645) by decide +kernel]
    rw [show 3778=768+3010 by decide,plus,show seek (50167809, 50331645) 768=(63801703, 268302711) by decide +kernel]
    rw [show 3010=768+2242 by decide,plus,show seek (63801703, 268302711) 768=(10869527, 262537175) by decide +kernel]
    rw [show 2242=768+1474 by decide,plus,show seek (10869527, 262537175) 768=(248661104, 248675455) by decide +kernel]
    rw [show 1474=768+706 by decide,plus,show seek (248661104, 248675455) 768=(250135970, 250607538) by decide +kernel]
    decide +kernel

end Rule30.LampStop.Borrow.Bell.Carrier
