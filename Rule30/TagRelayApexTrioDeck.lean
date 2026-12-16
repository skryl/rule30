import Rule30.TagRelayApexTrio

/-! One neutral word and a short list of words with one swap or
one directed merge. Their cyclic rotations cover every pair. -/

namespace Rule30.TagRelay.Apex.Trio
open HiddenTile.Holly.Home.Sixteen (Nibble)

set_option maxHeartbeats 10000000
set_option maxRecDepth 5000
set_option Elab.async false

structure Card where
  first : Letter
  bits : Nat
  merge : Bool
  src : Nibble
  dst : Nibble

def Card.body (c : Card) : Script := c.first::binary 50 c.bits

abbrev Index := Fin 21

def deck (id : Index) : Card :=
  match id.val with
  | 0 => ⟨.even,0x6524765247,false,0,0⟩
  | 1 => ⟨.odd,0x271f21829d553,false,1,2⟩
  | 2 => ⟨.even,0x157f82658a215,false,0,1⟩
  | 3 => ⟨.odd,0x5d3ac242634e,false,1,2⟩
  | 4 => ⟨.even,0x2e71c4a0e8009,false,1,2⟩
  | 5 => ⟨.odd,0xbd77a31ce5a,false,1,2⟩
  | 6 => ⟨.odd,0x1cc53ba3463c8,false,1,2⟩
  | 7 => ⟨.drop,0xeef4c113c855,true,1,7⟩
  | 8 => ⟨.drop,0x15472432c11f7,true,7,1⟩
  | 9 => ⟨.drop,0x247bb699d684a,true,1,7⟩
  | 10 => ⟨.drop,0x11ad4dc311636,true,7,1⟩
  | 11 => ⟨.drop,0x1ccdb56502b4f,true,1,7⟩
  | 12 => ⟨.drop,0x451df2cd12d5,true,1,7⟩
  | 13 => ⟨.drop,0x3e26002d10f73,true,1,7⟩
  | 14 => ⟨.drop,0xa849f7536ce1,true,7,1⟩
  | 15 => ⟨.drop,0x1295b6c67f58e,true,1,7⟩
  | 16 => ⟨.drop,0x8e507f5cbdd3,true,1,7⟩
  | 17 => ⟨.drop,0x11ed023beb6ff,true,1,7⟩
  | 18 => ⟨.drop,0x30ae91b544532,true,1,7⟩
  | 19 => ⟨.drop,0x3481a0898be51,true,1,7⟩
  | _ => ⟨.drop,0x180fe599b2b5a,true,1,7⟩

theorem deck_valid : ∀ id : Index, ∀ i : Nibble, act (deck id).body i=
    change (deck id).merge (deck id).src (deck id).dst i := by
  decide +kernel

theorem deck_drop : ∀ id : Index, (deck id).first=.drop ↔ (deck id).merge=true := by
  decide +kernel

end Rule30.TagRelay.Apex.Trio
