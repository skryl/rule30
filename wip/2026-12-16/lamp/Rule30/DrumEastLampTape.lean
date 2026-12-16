import Rule30.DrumEastDrive

/-! The return from a genuine lamp to a two-entry circulating store.
The same commands serve all eight ordinary and one-site test cases. -/
namespace Rule30.DrumEast.Lamp
open DrumMirror.Rail (Held copies check Bounds code)
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

def group0 : List Nat := [290592,458435,481572,109175,333991,53967,420938,279076,309420,99000,106461,287815,66438,448474,458459,363981]
theorem safe0 : group0.all safe=true := by decide +kernel

def group1 : List Nat := [98932,431566,422532,131994,179069,58188,387674,462641,89313,281281,305842,88094,420915,342239,308851,203340]
theorem safe1 : group1.all safe=true := by decide +kernel

def group2 : List Nat := [218586,138788,210589,395378,425349,469001,516879,326959,139411,111511,110717,426576,436305,375771,289289,154627]
theorem safe2 : group2.all safe=true := by decide +kernel

def group3 : List Nat := [22934,358964,89894,139265,108774,377281,344680,301643,269802,495679,58704,86519,326468,144511,116781,167762]
theorem safe3 : group3.all safe=true := by decide +kernel

def group4 : List Nat := [347104,502760,51581,154765,436208,294645,119668,386239,167032,180342,133984,176874,414904,381600,109996,104565]
theorem safe4 : group4.all safe=true := by decide +kernel

def group5 : List Nat := [144332,321856,426380,403358,87227,363850,104732,142336,325032,56309,507399,123955,336373,185327,311226,271846]
theorem safe5 : group5.all safe=true := by decide +kernel

def group6 : List Nat := [380660,102803,405716,278444,466266,335228,357074,342472,376058,442264,119142,326369,389215,179351,123014,128613]
theorem safe6 : group6.all safe=true := by decide +kernel

def group7 : List Nat := [518739,263796,481103,364019,87396,132965,268830,251304,464978,110347,267748,278538,421743,105624,451543,126627]
theorem safe7 : group7.all safe=true := by decide +kernel

def group8 : List Nat := [178657,381326,495687,298753,422676,173129,369697,287280,233337,465280,516940,335751,37169,458793,232927,176360]
theorem safe8 : group8.all safe=true := by decide +kernel

def group9 : List Nat := [410510,440849,254803,270783,354061,493287,344566,391975,383218,67620,281224,137831,246399,183832,321627,489597]
theorem safe9 : group9.all safe=true := by decide +kernel

def group10 : List Nat := [308729,312184,382247,118032,313379,104638,324813,390213,125456,319234,95889,267528,104676,41432,288344,311148]
theorem safe10 : group10.all safe=true := by decide +kernel

def group11 : List Nat := [219458,126598,209861,173763,112998,266811,85993,116929,137691,99955,313854,270704,456143,348601,465882,329222]
theorem safe11 : group11.all safe=true := by decide +kernel

def group12 : List Nat := [53954,443622,133678,179267,437870,436535,228567,298469,132260,457872,391065,119247,248706,417095,88435,506689]
theorem safe12 : group12.all safe=true := by decide +kernel

def group13 : List Nat := [445466,102796,382424,459424,323740,117607,366974,398056,108970,350259,499904,82966,380068,442202,239442,192452]
theorem safe13 : group13.all safe=true := by decide +kernel

def group14 : List Nat := [439974,218587,116143,132440,97070,231416,87557,465883,453139,365602,99699,119649,219768,365847,154955,502492]
theorem safe14 : group14.all safe=true := by decide +kernel

def group15 : List Nat := [490904,434252,247199,313436,69083,469012,172214,20540,128469,190407,100257,377772,435705,67264,241141,108539]
theorem safe15 : group15.all safe=true := by decide +kernel

def group16 : List Nat := [154626,171568,284580,416554,181897,378630,437607,444800,316774,139313,343836,369813,335392,453299,139410,162510,308274,363618,279022]
theorem safe16 : group16.all safe=true := by decide +kernel

def transport := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16

theorem protectedTransport : transport.all safe=true := by
  simp only [transport,List.all_append,safe0,safe1,safe2,safe3,safe4,safe5,safe6,safe7,safe8,safe9,safe10,safe11,safe12,safe13,safe14,safe15,safe16];rfl

end Rule30.DrumEast.Lamp

