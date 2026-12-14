import Rule30.WatchVaultTransfer

/-!
All twenty-three transitions on the stored and visible patterns,
including three routes used by single-cell comparisons. The bounds
are internal certificate sizes.
-/
namespace Rule30.Watched.Control.Motion.Vault

set_option maxHeartbeats 280000000
set_option maxRecDepth 24000

theorem Slot.kept (s : Slot) : Effect s.pattern s.waited.pattern hold := by
  cases s
  all_goals exact checked (limit:=3) (by decide +kernel)

theorem Slot.transfer (s : Slot) (b : Bool) : Transfer s b := by
  cases s <;> cases b
  · exact Vault.transfer (limit:=4) (q:=⟨64,
      [0x254a8c0480073757, 0x754a8c0480073757, 0xf54a8c0480073757]⟩) (by decide +kernel)
  · exact Vault.transfer (limit:=3) (q:=⟨73,
      [0x7a254a8c0480073757, 0x17a254a8c0480073757]⟩) (by decide +kernel)
  · exact Vault.transfer (limit:=5) (q:=⟨67,
      [0x10c2e0c0480073757, 0x20c2e0c0480073757, 0x50c2e0c0480073757,
        0x60c2e0c0480073757]⟩) (by decide +kernel)
  · exact Vault.transfer (limit:=12) (q:=⟨77,
      [0x5a9524890fc80073757, 0x9a9524890fc80073757, 0xb29524890fc80073757,
        0xee9524890fc80073757, 0x1329524890fc80073757, 0x15a9524890fc80073757,
        0x19a9524890fc80073757, 0x1b29524890fc80073757, 0x1da9524890fc80073757,
        0x1ee9524890fc80073757]⟩) (by decide +kernel)
  · exact Vault.transfer (limit:=3) (q:=⟨69,
      [0xa0c2e0c0480073757, 0x120c2e0c0480073757, 0x1a0c2e0c0480073757]⟩) (by decide +kernel)
  · exact Vault.transfer (limit:=7) (q:=⟨70,
      [0xd3cd490fc80073757, 0x193cd490fc80073757, 0x1d3cd490fc80073757,
        0x2d3cd490fc80073757, 0x393cd490fc80073757, 0x3d3cd490fc80073757]⟩) (by decide +kernel)
  · exact Vault.transfer (limit:=4) (q:=⟨73,
      [0x920c2e0c0480073757, 0x1920c2e0c0480073757, 0x1d20c2e0c0480073757]⟩) (by decide +kernel)
  · exact Vault.transfer (limit:=17) (q:=⟨72,
      [0xd3cd490fc80073757, 0x193cd490fc80073757, 0x1d3cd490fc80073757,
        0x593cd490fc80073757, 0x7d3cd490fc80073757, 0x993cd490fc80073757,
        0x9d3cd490fc80073757, 0xb93cd490fc80073757, 0xd93cd490fc80073757,
        0xdd3cd490fc80073757, 0xf93cd490fc80073757, 0xfd3cd490fc80073757]⟩) (by decide +kernel)
  · exact Vault.transfer (limit:=6) (q:=⟨65,
      [0x254a8c0480073757, 0x754a8c0480073757, 0xf54a8c0480073757, 0x1254a8c0480073757,
        0x1754a8c0480073757, 0x1f54a8c0480073757]⟩) (by decide +kernel)
  · exact Vault.transfer (limit:=6) (q:=⟨67,
      [0x1754a8c0480073757, 0x2254a8c0480073757, 0x2754a8c0480073757,
        0x5754a8c0480073757, 0x6254a8c0480073757, 0x7754a8c0480073757]⟩) (by decide +kernel)
  · exact Vault.transfer (limit:=4) (q:=⟨64,
      [0x254a8c0480073757, 0x754a8c0480073757, 0xf54a8c0480073757]⟩) (by decide +kernel)
  · exact Vault.transfer (limit:=4) (q:=⟨64,
      [0x254a8c0480073757, 0x754a8c0480073757, 0xf54a8c0480073757]⟩) (by decide +kernel)

theorem View.written (v : View) :
    Effect v.pattern v.save.pattern stroke := by
  cases v
  · exact checked (limit:=4) (by decide +kernel)
  · exact checked (limit:=8) (by decide +kernel)
  · exact checked (limit:=11) (by decide +kernel)
  · exact checked (limit:=6) (by decide +kernel)
  · exact checked (limit:=5) (by decide +kernel)

end Rule30.Watched.Control.Motion.Vault
