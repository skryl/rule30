import Rule30.DrumEastDrive

/-! The same second release serves both possible first-register
values. Every command is a shielded 13-tick turn. -/
namespace Rule30.DrumEast.Fifo
open DrumMirror.Rail (Held copies check Bounds code)
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

def group0 : List Nat := [319205,327891,191629,339237,335706,336172,459778,287847,454830,405929,514177,512557,421719,490555,56165]
theorem safe0 : group0.all safe=true := by decide +kernel

def group1 : List Nat := [229754,263300,109996,309352,446379,55221,86373,343208,191148,179550,167980,232398,264867,428121,301238]
theorem safe1 : group1.all safe=true := by decide +kernel

def group2 : List Nat := [144877,451501,327847,136807,161841,450393,273077,470607,366564,218899,291764,380427,445318,459284,87160]
theorem safe2 : group2.all safe=true := by decide +kernel

def group3 : List Nat := [316919,324005,21035,143806,136255,507591,491308,251804,279298,437921,353534,133972,312000,232803,421027]
theorem safe3 : group3.all safe=true := by decide +kernel

def group4 : List Nat := [185343,429123,55058,514505,343821,134091,60093,117613,291582,461426,152943,305677,494781,444319,427109]
theorem safe4 : group4.all safe=true := by decide +kernel

def group5 : List Nat := [343559,338282,174363,466872,106780,363975,147226,140331,454215,56174,503080,396214,218368,287856,285274]
theorem safe5 : group5.all safe=true := by decide +kernel

def group6 : List Nat := [359863,108378,110395,337970,357122,75886,128614,202918,257477,447925,64996,472400,289378,110878,56858]
theorem safe6 : group6.all safe=true := by decide +kernel

def group7 : List Nat := [295493,311111,55680,20685,9317,291001,481587,418907,135890,87567,352722,238786,231265,425659,151558]
theorem safe7 : group7.all safe=true := by decide +kernel

def group8 : List Nat := [63640,37170,100188,217324,355637,428505,226972,110592,406231,313638,140317,197888,315659,147168,323610]
theorem safe8 : group8.all safe=true := by decide +kernel

def second := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8

theorem protectedSecond : second.all safe=true := by
  simp only [second,List.all_append,safe0,safe1,safe2,safe3,safe4,safe5,safe6,safe7,safe8];rfl

end Rule30.DrumEast.Fifo
