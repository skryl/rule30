import Rule30.ForwardLoomDrum

/-! A one-sided cone check at each already certified checkpoint of
the 1,095-tick crossing. Each interval uses only its starting prefix. -/
namespace Rule30.ForwardLoom.Drum
open HiddenTile Weave Weave.Block Weave.WeighZero
open Ruler (frame)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option Elab.async false

private theorem screen0 : test state0 1095 0 64=true ∧ test state0 1115 0 64=true := by decide +kernel
private theorem screen64 : test state64 1095 64 64=true ∧ test state64 1115 64 64=true := by decide +kernel
private theorem screen128 : test state128 1095 128 64=true ∧ test state128 1115 128 64=true := by decide +kernel
private theorem screen192 : test state192 1095 192 64=true ∧ test state192 1115 192 64=true := by decide +kernel
private theorem screen256 : test state256 1095 256 64=true ∧ test state256 1115 256 64=true := by decide +kernel
private theorem screen320 : test state320 1095 320 64=true ∧ test state320 1115 320 64=true := by decide +kernel
private theorem screen384 : test state384 1095 384 64=true ∧ test state384 1115 384 64=true := by decide +kernel
private theorem screen448 : test state448 1095 448 64=true ∧ test state448 1115 448 64=true := by decide +kernel
private theorem screen512 : test state512 1095 512 64=true ∧ test state512 1115 512 64=true := by decide +kernel
private theorem screen576 : test state576 1095 576 64=true ∧ test state576 1115 576 64=true := by decide +kernel
private theorem screen640 : test state640 1095 640 64=true ∧ test state640 1115 640 64=true := by decide +kernel
private theorem screen704 : test state704 1095 704 64=true ∧ test state704 1115 704 64=true := by decide +kernel
private theorem screen768 : test state768 1095 768 64=true ∧ test state768 1115 768 64=true := by decide +kernel
private theorem screen832 : test state832 1095 832 64=true ∧ test state832 1115 832 64=true := by decide +kernel
private theorem screen896 : test state896 1095 896 64=true ∧ test state896 1115 896 64=true := by decide +kernel
private theorem screen960 : test state960 1095 960 64=true ∧ test state960 1115 960 64=true := by decide +kernel
private theorem screen1024 : test state1024 1095 1024 60=true ∧ test state1024 1115 1024 28=true := by decide +kernel

theorem screen_all {x : Row} {j : Int} (h : state0.On x j) :
    Diagonal x j 1095 0 1084 ∧ Diagonal x j 1115 0 1052 ∧ state1024.On (frame x 1024) j ∧
      frame x 1084 (j+11)≠(field weigh (2+1084)).testBit 11 := by
  have h0 : state0.On (frame x 0) j := by rw [Ruler.origin]; exact h
  have d0 := screen screen0.1 (by decide) h0
  have e0 := screen screen0.2 (by decide) h0
  have h64 := (path0 h0).2
  rw [←Ruler.add] at h64
  have d64 := screen screen64.1 (by decide) h64
  have e64 := screen screen64.2 (by decide) h64
  have h128 := (path64 h64).2
  rw [←Ruler.add] at h128
  have d128 := screen screen128.1 (by decide) h128
  have e128 := screen screen128.2 (by decide) h128
  have h192 := (path128 h128).2
  rw [←Ruler.add] at h192
  have d192 := screen screen192.1 (by decide) h192
  have e192 := screen screen192.2 (by decide) h192
  have h256 := (path192 h192).2
  rw [←Ruler.add] at h256
  have d256 := screen screen256.1 (by decide) h256
  have e256 := screen screen256.2 (by decide) h256
  have h320 := (path256 h256).2
  rw [←Ruler.add] at h320
  have d320 := screen screen320.1 (by decide) h320
  have e320 := screen screen320.2 (by decide) h320
  have h384 := (path320 h320).2
  rw [←Ruler.add] at h384
  have d384 := screen screen384.1 (by decide) h384
  have e384 := screen screen384.2 (by decide) h384
  have h448 := (path384 h384).2
  rw [←Ruler.add] at h448
  have d448 := screen screen448.1 (by decide) h448
  have e448 := screen screen448.2 (by decide) h448
  have h512 := (path448 h448).2
  rw [←Ruler.add] at h512
  have d512 := screen screen512.1 (by decide) h512
  have e512 := screen screen512.2 (by decide) h512
  have h576 := (path512 h512).2
  rw [←Ruler.add] at h576
  have d576 := screen screen576.1 (by decide) h576
  have e576 := screen screen576.2 (by decide) h576
  have h640 := (path576 h576).2
  rw [←Ruler.add] at h640
  have d640 := screen screen640.1 (by decide) h640
  have e640 := screen screen640.2 (by decide) h640
  have h704 := (path640 h640).2
  rw [←Ruler.add] at h704
  have d704 := screen screen704.1 (by decide) h704
  have e704 := screen screen704.2 (by decide) h704
  have h768 := (path704 h704).2
  rw [←Ruler.add] at h768
  have d768 := screen screen768.1 (by decide) h768
  have e768 := screen screen768.2 (by decide) h768
  have h832 := (path768 h768).2
  rw [←Ruler.add] at h832
  have d832 := screen screen832.1 (by decide) h832
  have e832 := screen screen832.2 (by decide) h832
  have h896 := (path832 h832).2
  rw [←Ruler.add] at h896
  have d896 := screen screen896.1 (by decide) h896
  have e896 := screen screen896.2 (by decide) h896
  have h960 := (path896 h896).2
  rw [←Ruler.add] at h960
  have d960 := screen screen960.1 (by decide) h960
  have e960 := screen screen960.2 (by decide) h960
  have h1024 := (path960 h960).2
  rw [←Ruler.add] at h1024
  have d1024 := screen screen1024.1 (by decide) h1024
  have e1024 := screen screen1024.2 (by decide) h1024
  refine ⟨?_,?_,h1024,strike h1024⟩
  exact d0.add (d64.add (d128.add (d192.add (d256.add (d320.add (d384.add (d448.add (d512.add (d576.add (d640.add (d704.add (d768.add (d832.add (d896.add (d960.add (d1024))))))))))))))))
  exact e0.add (e64.add (e128.add (e192.add (e256.add (e320.add (e384.add (e448.add (e512.add (e576.add (e640.add (e704.add (e768.add (e832.add (e896.add (e960.add (e1024))))))))))))))))
end Rule30.ForwardLoom.Drum
