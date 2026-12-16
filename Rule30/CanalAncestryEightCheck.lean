import Rule30.CanalAncestryEightTable

/-! Separate kernel reductions bound peak memory. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry.Eight
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000
set_option Elab.async false

private theorem part0 : ∀ i : Fin 96, proof.accepts (0+i.val)=true := by decide +kernel
private theorem part1 : ∀ i : Fin 96, proof.accepts (96+i.val)=true := by decide +kernel
private theorem part2 : ∀ i : Fin 96, proof.accepts (192+i.val)=true := by decide +kernel
private theorem part3 : ∀ i : Fin 96, proof.accepts (288+i.val)=true := by decide +kernel
private theorem part4 : ∀ i : Fin 96, proof.accepts (384+i.val)=true := by decide +kernel
private theorem part5 : ∀ i : Fin 96, proof.accepts (480+i.val)=true := by decide +kernel
private theorem part6 : ∀ i : Fin 96, proof.accepts (576+i.val)=true := by decide +kernel
private theorem part7 : ∀ i : Fin 96, proof.accepts (672+i.val)=true := by decide +kernel
private theorem part8 : ∀ i : Fin 96, proof.accepts (768+i.val)=true := by decide +kernel
private theorem part9 : ∀ i : Fin 96, proof.accepts (864+i.val)=true := by decide +kernel
private theorem part10 : ∀ i : Fin 96, proof.accepts (960+i.val)=true := by decide +kernel
private theorem part11 : ∀ i : Fin 96, proof.accepts (1056+i.val)=true := by decide +kernel
private theorem part12 : ∀ i : Fin 96, proof.accepts (1152+i.val)=true := by decide +kernel

theorem checked (i : Fin size) : proof.accepts i.val=true := by
  have u : i.val<1248 := i.isLt
  by_cases h0 : i.val<96
  · have k := part0 ⟨i.val-0,by omega⟩
    simpa only [show 0+(i.val-0)=i.val by omega] using k
  by_cases h1 : i.val<192
  · have k := part1 ⟨i.val-96,by omega⟩
    simpa only [show 96+(i.val-96)=i.val by omega] using k
  by_cases h2 : i.val<288
  · have k := part2 ⟨i.val-192,by omega⟩
    simpa only [show 192+(i.val-192)=i.val by omega] using k
  by_cases h3 : i.val<384
  · have k := part3 ⟨i.val-288,by omega⟩
    simpa only [show 288+(i.val-288)=i.val by omega] using k
  by_cases h4 : i.val<480
  · have k := part4 ⟨i.val-384,by omega⟩
    simpa only [show 384+(i.val-384)=i.val by omega] using k
  by_cases h5 : i.val<576
  · have k := part5 ⟨i.val-480,by omega⟩
    simpa only [show 480+(i.val-480)=i.val by omega] using k
  by_cases h6 : i.val<672
  · have k := part6 ⟨i.val-576,by omega⟩
    simpa only [show 576+(i.val-576)=i.val by omega] using k
  by_cases h7 : i.val<768
  · have k := part7 ⟨i.val-672,by omega⟩
    simpa only [show 672+(i.val-672)=i.val by omega] using k
  by_cases h8 : i.val<864
  · have k := part8 ⟨i.val-768,by omega⟩
    simpa only [show 768+(i.val-768)=i.val by omega] using k
  by_cases h9 : i.val<960
  · have k := part9 ⟨i.val-864,by omega⟩
    simpa only [show 864+(i.val-864)=i.val by omega] using k
  by_cases h10 : i.val<1056
  · have k := part10 ⟨i.val-960,by omega⟩
    simpa only [show 960+(i.val-960)=i.val by omega] using k
  by_cases h11 : i.val<1152
  · have k := part11 ⟨i.val-1056,by omega⟩
    simpa only [show 1056+(i.val-1056)=i.val by omega] using k
  by_cases h12 : i.val<1248
  · have k := part12 ⟨i.val-1152,by omega⟩
    simpa only [show 1152+(i.val-1152)=i.val by omega] using k
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry.Eight
