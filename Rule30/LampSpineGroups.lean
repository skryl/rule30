import Rule30.LampSpineTable

/-!
The nine possible sites and eight groups of 256 prefixes. Each check
includes every eastern suffix needed by the two eight-tick cones.
-/
namespace Rule30.Quick.LampSpine
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000

private theorem part00 : group 0 0 := by decide +kernel
private theorem part01 : group 0 1 := by decide +kernel
private theorem part02 : group 0 2 := by decide +kernel
private theorem part03 : group 0 3 := by decide +kernel
private theorem part04 : group 0 4 := by decide +kernel
private theorem part05 : group 0 5 := by decide +kernel
private theorem part06 : group 0 6 := by decide +kernel
private theorem part07 : group 0 7 := by decide +kernel
private theorem part10 : group 1 0 := by decide +kernel
private theorem part11 : group 1 1 := by decide +kernel
private theorem part12 : group 1 2 := by decide +kernel
private theorem part13 : group 1 3 := by decide +kernel
private theorem part14 : group 1 4 := by decide +kernel
private theorem part15 : group 1 5 := by decide +kernel
private theorem part16 : group 1 6 := by decide +kernel
private theorem part17 : group 1 7 := by decide +kernel
private theorem part20 : group 2 0 := by decide +kernel
private theorem part21 : group 2 1 := by decide +kernel
private theorem part22 : group 2 2 := by decide +kernel
private theorem part23 : group 2 3 := by decide +kernel
private theorem part24 : group 2 4 := by decide +kernel
private theorem part25 : group 2 5 := by decide +kernel
private theorem part26 : group 2 6 := by decide +kernel
private theorem part27 : group 2 7 := by decide +kernel
private theorem part30 : group 3 0 := by decide +kernel
private theorem part31 : group 3 1 := by decide +kernel
private theorem part32 : group 3 2 := by decide +kernel
private theorem part33 : group 3 3 := by decide +kernel
private theorem part34 : group 3 4 := by decide +kernel
private theorem part35 : group 3 5 := by decide +kernel
private theorem part36 : group 3 6 := by decide +kernel
private theorem part37 : group 3 7 := by decide +kernel
private theorem part40 : group 4 0 := by decide +kernel
private theorem part41 : group 4 1 := by decide +kernel
private theorem part42 : group 4 2 := by decide +kernel
private theorem part43 : group 4 3 := by decide +kernel
private theorem part44 : group 4 4 := by decide +kernel
private theorem part45 : group 4 5 := by decide +kernel
private theorem part46 : group 4 6 := by decide +kernel
private theorem part47 : group 4 7 := by decide +kernel
private theorem part50 : group 5 0 := by decide +kernel
private theorem part51 : group 5 1 := by decide +kernel
private theorem part52 : group 5 2 := by decide +kernel
private theorem part53 : group 5 3 := by decide +kernel
private theorem part54 : group 5 4 := by decide +kernel
private theorem part55 : group 5 5 := by decide +kernel
private theorem part56 : group 5 6 := by decide +kernel
private theorem part57 : group 5 7 := by decide +kernel
private theorem part60 : group 6 0 := by decide +kernel
private theorem part61 : group 6 1 := by decide +kernel
private theorem part62 : group 6 2 := by decide +kernel
private theorem part63 : group 6 3 := by decide +kernel
private theorem part64 : group 6 4 := by decide +kernel
private theorem part65 : group 6 5 := by decide +kernel
private theorem part66 : group 6 6 := by decide +kernel
private theorem part67 : group 6 7 := by decide +kernel
private theorem part70 : group 7 0 := by decide +kernel
private theorem part71 : group 7 1 := by decide +kernel
private theorem part72 : group 7 2 := by decide +kernel
private theorem part73 : group 7 3 := by decide +kernel
private theorem part74 : group 7 4 := by decide +kernel
private theorem part75 : group 7 5 := by decide +kernel
private theorem part76 : group 7 6 := by decide +kernel
private theorem part77 : group 7 7 := by decide +kernel
private theorem part80 : group 8 0 := by decide +kernel
private theorem part81 : group 8 1 := by decide +kernel
private theorem part82 : group 8 2 := by decide +kernel
private theorem part83 : group 8 3 := by decide +kernel
private theorem part84 : group 8 4 := by decide +kernel
private theorem part85 : group 8 5 := by decide +kernel
private theorem part86 : group 8 6 := by decide +kernel
private theorem part87 : group 8 7 := by decide +kernel

theorem groups (i r : Nat) (hi : i<9) (hr : r<8) : group i r := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact part00
  · exact part01
  · exact part02
  · exact part03
  · exact part04
  · exact part05
  · exact part06
  · exact part07
  · exact part10
  · exact part11
  · exact part12
  · exact part13
  · exact part14
  · exact part15
  · exact part16
  · exact part17
  · exact part20
  · exact part21
  · exact part22
  · exact part23
  · exact part24
  · exact part25
  · exact part26
  · exact part27
  · exact part30
  · exact part31
  · exact part32
  · exact part33
  · exact part34
  · exact part35
  · exact part36
  · exact part37
  · exact part40
  · exact part41
  · exact part42
  · exact part43
  · exact part44
  · exact part45
  · exact part46
  · exact part47
  · exact part50
  · exact part51
  · exact part52
  · exact part53
  · exact part54
  · exact part55
  · exact part56
  · exact part57
  · exact part60
  · exact part61
  · exact part62
  · exact part63
  · exact part64
  · exact part65
  · exact part66
  · exact part67
  · exact part70
  · exact part71
  · exact part72
  · exact part73
  · exact part74
  · exact part75
  · exact part76
  · exact part77
  · exact part80
  · exact part81
  · exact part82
  · exact part83
  · exact part84
  · exact part85
  · exact part86
  · exact part87

end Rule30.Quick.LampSpine
