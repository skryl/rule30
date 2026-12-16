import Rule30.DrumEastDrive

/-! Common 132-turn transport for the two-bit rotating store.
Every command is shielded against arbitrary activity in the east. -/
namespace Rule30.DrumEast.Roll
open DrumMirror.Rail (Held copies check Bounds code)
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

def group0 : List Nat := [319205,327891,191629,341599,382430,104496,117462,368634,140728,457814,106235,203411,365920,336805,513337,9290]
theorem safe0 : group0.all safe=true := by decide +kernel

def group1 : List Nat := [114340,459415,337938,298608,134986,399870,333573,425751,223917,118064,189460,268247,170180,475560,395993,169915]
theorem safe1 : group1.all safe=true := by decide +kernel

def group2 : List Nat := [416865,144055,452570,450664,361634,321601,117521,176831,84007,328237,386509,470485,468680,250055,283802,246351]
theorem safe2 : group2.all safe=true := by decide +kernel

def group3 : List Nat := [72313,230694,82657,222127,23294,406602,440165,456847,298894,191839,362091,384085,439699,200656,281292,499904]
theorem safe3 : group3.all safe=true := by decide +kernel

def group4 : List Nat := [64730,270270,21204,175350,348743,170287,270007,160752,110123,421018,287833,345071,174123,33416,197031,359365]
theorem safe4 : group4.all safe=true := by decide +kernel

def group5 : List Nat := [516877,145418,91324,354587,43807,293364,330899,150879,344996,377536,238868,365275,135081,210425,158444,64834]
theorem safe5 : group5.all safe=true := by decide +kernel

def group6 : List Nat := [185765,368478,251162,348690,414983,144169,168285,111209,347202,341825,459633,300847,57014,331685,351482,495359]
theorem safe6 : group6.all safe=true := by decide +kernel

def group7 : List Nat := [134705,185692,455592,119667,331373,111343,384284,175437,396864,157478,411480,272066,273666,496254,70167,321104,280604,383316,461693,113490]
theorem safe7 : group7.all safe=true := by decide +kernel

def transport := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7

theorem protectedTransport : transport.all safe=true := by
  simp only [transport,List.all_append,safe0,safe1,safe2,safe3,safe4,safe5,safe6,safe7];rfl

end Rule30.DrumEast.Roll
