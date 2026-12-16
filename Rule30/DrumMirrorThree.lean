import Rule30.DrumMirror

namespace Rule30.DrumMirror
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false

def first : Pad := ⟨3,1,
  0x2c02da83755c5f67ac91b2ce3bd97f7a9d7b21a0accf2f6ec897e1d0709a07d354ed197e33c872b6cb77fe21005975c2fa65e176e3385538868⟩
def third : Pad := ⟨3,3,
  0x9d8cff0f53f43cea083c812993f27d802c3bb035396628582aa736a8e521d050f5038a794093e011f738021a2271e21dcfb1f2229cff072e25d82a899a7d7ddbc52dd8a88ab407⟩
def fourth : Pad := ⟨3,4,
  0xefbfd8cc164b7035d74672066830c7c86904d9e8f31c33d7636636b6e1e1a697b5261328ced79be222a68f6733d16037a9b3eedc08f5b69bab273ce3209c1a68d0b3c6c4818d176f4a470441f2e7d⟩

theorem first_ok : Valid first := by unfold Valid;decide +kernel

theorem third_ok : Valid third := by unfold Valid;decide +kernel

theorem fourth_ok : Valid fourth := by unfold Valid;decide +kernel

theorem first_read (tail : Row) (w : Fin 8) (i : Fin 3) :
    play first w.val tail (39*(1+3*i.val)) (site (1+3*i.val))=w.val.testBit i.val :=
  read first_ok tail w i

theorem third_read (tail : Row) (w : Fin 8) (i : Fin 3) :
    play third w.val tail (39*(3+3*i.val)) (site (3+3*i.val))=w.val.testBit i.val :=
  read third_ok tail w i

theorem fourth_read (tail : Row) (w : Fin 8) (i : Fin 3) :
    play fourth w.val tail (39*(4+3*i.val)) (site (4+3*i.val))=w.val.testBit i.val :=
  read fourth_ok tail w i

end Rule30.DrumMirror
